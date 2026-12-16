//! An interpreter environment read from module files: the IR of a module and of everything it
//! imports, indexed by declaration name and decoded and compiled on first use.
//!
//! Besides the IR (`.ir` for module-system modules, else the `.olean`), each module's `.olean`
//! provides the `[builtin_init]` and `[export]` attributes the interpreter consults.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock, RwLock};

use slean_olean::{Image, ModuleData, Ptr};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, compile, intern, name_of};
use crate::decode::{Decoder, View};
use crate::interp::{Env, register_env, type_returns_uint32};
use crate::load::{FileObj, find_module_file};
use crate::name::{Name, package_symbol_prefix};
use crate::types::Decl;

/// spec 038 FR3: the cached `.olean` of the module `m` when a search-path directory holds it
/// natively (a store, such as a release's Lean core with no `.olean` files, or the module's own
/// `.slean`), its other parts (the `.ir` among them) beside it; `None` when no directory does or
/// the region cache cannot be written.
fn held_natively(search_path: &[PathBuf], m: &Name) -> Option<PathBuf> {
    let comps: Vec<String> = m
        .comps()
        .iter()
        .map(|c| match c {
            crate::name::Comp::Str(s) => s.to_string(),
            crate::name::Comp::Num(n) => n.to_string(),
        })
        .collect();
    search_path
        .iter()
        .find_map(|dir| slean_db::native::resolve(search_path, dir, &comps))
        .and_then(Result::ok)
}

struct Module {
    name: Name,
    img: Image,
    package: Option<String>,
    /// A module-system file (`module` header).
    is_module: bool,
    /// Imports, with their `meta` flag.
    imports: Vec<(Name, bool)>,
    /// `[builtin_init]` and `[init]` pairs, in attribute order (anonymous initializer: an
    /// `IO Unit` initialization function).
    builtin_inits: Vec<(Name, Name)>,
    inits: Vec<(Name, Name)>,
    /// Declarations marked `meta` (`Lean.metaExt`).
    meta: HashSet<Name>,
}

/// What compiling a module's initialization function needs to know about it (see
/// `emitInitFn` in `src/Lean/Compiler/LCNF/EmitC.lean`).
#[derive(Clone, Debug)]
pub struct ModuleInfo {
    pub name: Name,
    pub package: Option<String>,
    pub is_module: bool,
    /// Imports: module, `meta` flag, package of the imported module.
    pub imports: Vec<(Name, bool, Option<String>)>,
    /// The module's IR declarations, sorted by name.
    pub decls: Vec<Name>,
    /// `[builtin_init]` then `[init]` pairs, in attribute order, and whether they are `[builtin_init]`.
    pub inits: Vec<(Name, Name, bool)>,
    pub meta: HashSet<Name>,
    /// Whether the module's imports include a module of package `Lean` (`usesModuleFrom`).
    pub uses_lean: bool,
}

pub struct FileEnv {
    mods: Vec<Module>,
    /// Declaration name → (module, `Decl` object).
    index: HashMap<Name, (usize, Ptr)>,
    /// `[init]` declarations → their initializer (anonymous for `IO Unit` initializers).
    init: HashMap<Name, Name>,
    /// `[builtin_init]` declarations → their initializer.
    builtin_init: HashMap<Name, Name>,
    /// `[export]` names.
    exports: HashMap<Name, String>,
    /// Modules in import order (dependencies first), with their `[init]` pairs.
    pub module_order: Vec<(Name, Vec<(Name, Name)>)>,
    main_returns_uint32: bool,
    prefer_native: bool,
    codes: RwLock<HashMap<FnId, Option<Arc<Code>>>>,
    reg: OnceLock<usize>,
    /// This environment, once shared ([`FileEnv::into_env`]): for compiling code just in time.
    me: OnceLock<std::sync::Weak<FileEnv>>,
}

fn err<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

pub(crate) fn open_ir(ir: &Path) -> Result<Image, String> {
    Image::open_chain(&[ir.with_extension("ir.sig"), ir.to_path_buf()]).map_err(err(ir))
}

/// The entries of extension `ext` of the module data in `img`.
pub(crate) fn entries(img: &Image, md: &ModuleData, ext: &str) -> Result<Vec<Ptr>, String> {
    match crate::load::ext_entries(img, md, ext).map_err(|e| e.to_string())? {
        Some(arr) => Ok(img.array(arr).map_err(|e| e.to_string())?.collect()),
        None => Ok(Vec::new()),
    }
}

/// The `(Name × Name)` entries of a parametric attribute.
fn name_pairs(
    img: &Image,
    md: &ModuleData,
    ext: &str,
    dec: &mut Decoder,
) -> Result<Vec<(Name, Name)>, String> {
    let mut out = Vec::new();
    for p in entries(img, md, ext)? {
        let o = FileObj { img, ptr: p };
        let mut f = |i| -> Result<Name, String> {
            dec.name(o.field(i).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())
        };
        out.push((f(0)?, f(1)?));
    }
    Ok(out)
}

impl FileEnv {
    /// Loads the IR of the modules `roots` and of all their imports, found under `search_path`.
    pub fn open_modules(roots: &[Name], search_path: &[PathBuf]) -> Result<FileEnv, String> {
        let mut env = FileEnv::empty();
        let mut dec = Decoder::new();
        let mut seen = HashSet::new();
        for m in roots {
            env.load_module(m, search_path, &mut seen, &mut dec)?;
        }
        Ok(env)
    }

    fn empty() -> FileEnv {
        FileEnv {
            mods: Vec::new(),
            index: HashMap::new(),
            init: HashMap::new(),
            builtin_init: HashMap::new(),
            exports: HashMap::new(),
            module_order: Vec::new(),
            main_returns_uint32: false,
            prefer_native: true,
            codes: RwLock::new(HashMap::new()),
            reg: OnceLock::new(),
            me: OnceLock::new(),
        }
    }

    /// Loads the IR of the module in `main` (an `.olean` of a non-module file, or a module's
    /// `.ir`) and of all its imports found under `search_path`.
    pub fn open(main: &Path, search_path: &[PathBuf]) -> Result<FileEnv, String> {
        let mut env = FileEnv::empty();
        let mut dec = Decoder::new();
        let (ir_img, olean_img) = if main.extension().is_some_and(|e| e == "ir") {
            let olean = main.with_extension("olean");
            let o = if olean.is_file() {
                Some(Image::open_chain(&[&olean]).map_err(err(&olean))?)
            } else {
                None
            };
            (open_ir(main)?, o)
        } else {
            let olean = Image::open_chain(&[main]).map_err(err(main))?;
            let md = ModuleData::read(&olean, olean.root()).map_err(err(main))?;
            if md.is_module {
                // A module-system file keeps its full IR in the `.ir` next to its `.olean`.
                (open_ir(&main.with_extension("ir"))?, Some(olean))
            } else {
                (Image::open_chain(&[main]).map_err(err(main))?, Some(olean))
            }
        };
        if let Some(o) = &olean_img {
            let md = ModuleData::read(o, o.root()).map_err(err(main))?;
            for (i, &n) in md.const_names.iter().enumerate() {
                if o.name_is(n, "main").map_err(|e| e.to_string())? {
                    env.main_returns_uint32 = type_returns_uint32(FileObj {
                        img: o,
                        ptr: md.constants[i],
                    })
                    .map_err(err(main))?;
                }
            }
        }
        let md = ModuleData::read(&ir_img, ir_img.root()).map_err(err(main))?;
        let mut seen = HashSet::new();
        // Imports first (depth-first, dependencies before dependents), then the main module.
        for m in Self::imports(&ir_img, &md, &mut dec)? {
            env.load_module(&m, search_path, &mut seen, &mut dec)?;
        }
        env.add_module(Name::from_dotted("_main"), ir_img, olean_img, &mut dec)?;
        Ok(env)
    }

    /// Whether to call native code for every function that has it (`interpreter.prefer_native`,
    /// default true); otherwise only for `extern` and `[init]` declarations.
    pub fn set_prefer_native(&mut self, prefer: bool) {
        self.prefer_native = prefer;
    }

    fn imports(img: &Image, md: &ModuleData, dec: &mut Decoder) -> Result<Vec<Name>, String> {
        Ok(Self::imports_with_meta(img, md, dec)?
            .into_iter()
            .map(|(n, _)| n)
            .collect())
    }

    fn imports_with_meta(
        img: &Image,
        md: &ModuleData,
        dec: &mut Decoder,
    ) -> Result<Vec<(Name, bool)>, String> {
        md.imports
            .iter()
            .map(|i| {
                dec.name(FileObj { img, ptr: i.module })
                    .map(|n| (n, i.is_meta))
                    .map_err(|e| e.to_string())
            })
            .collect()
    }

    fn load_module(
        &mut self,
        m: &Name,
        search_path: &[PathBuf],
        seen: &mut HashSet<Name>,
        dec: &mut Decoder,
    ) -> Result<(), String> {
        if !seen.insert(m.clone()) {
            return Ok(());
        }
        let olean =
            find_module_file(search_path, m, "olean").or_else(|| held_natively(search_path, m));
        let olean_img = match &olean {
            Some(p) => Some(Image::open_chain(&[p]).map_err(err(p))?),
            None => None,
        };
        let ir = find_module_file(search_path, m, "ir").or_else(|| {
            olean.as_ref().map(|o| o.with_extension("ir")).filter(|p| {
                p.is_file() || slean_olean::archive::read_content_addressed(p).is_some()
            })
        });
        let img = if let Some(ir) = ir {
            open_ir(&ir)?
        } else if let Some(p) = &olean {
            Image::open_chain(&[p]).map_err(err(p))?
        } else {
            return Err(format!("module {m} not found in the search path"));
        };
        let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{m}: {e}"))?;
        for i in Self::imports(&img, &md, dec)? {
            self.load_module(&i, search_path, seen, dec)?;
        }
        self.add_module(m.clone(), img, olean_img, dec)
    }

    fn add_module(
        &mut self,
        m: Name,
        img: Image,
        olean: Option<Image>,
        dec: &mut Decoder,
    ) -> Result<(), String> {
        let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{m}: {e}"))?;
        let idx = self.mods.len();
        for p in entries(&img, &md, "Lean.IR.declMapExt")? {
            let o = FileObj { img: &img, ptr: p };
            let name = dec
                .name(o.field(0).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
            self.index.insert(name, (idx, p));
        }
        let inits = name_pairs(&img, &md, "Lean.regularInitAttr", dec)?;
        for (d, i) in &inits {
            self.init.insert(d.clone(), i.clone());
        }
        let mut is_module = md.is_module;
        let mut builtin_inits = Vec::new();
        let mut meta = HashSet::new();
        if let Some(o) = &olean {
            let omd = ModuleData::read(o, o.root()).map_err(|e| format!("{m}: {e}"))?;
            is_module = omd.is_module;
            for (d, i) in name_pairs(o, &omd, "Lean.builtinInitAttr", dec)? {
                self.builtin_init.insert(d.clone(), i.clone());
                builtin_inits.push((d, i));
            }
            for (d, e) in name_pairs(o, &omd, "Lean.exportAttr", dec)? {
                self.exports
                    .insert(d, e.last_str().unwrap_or_default().to_string());
            }
            for p in entries(o, &omd, "Lean.metaExt")? {
                meta.insert(
                    dec.name(FileObj { img: o, ptr: p })
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        let mut package = None;
        if let Some(&p) = entries(&img, &md, "Lean.modPkgExt")?.first() {
            let o = FileObj { img: &img, ptr: p };
            if !o.is_scalar() {
                package = Some(
                    o.field(0)
                        .and_then(|s| s.string())
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        let imports = Self::imports_with_meta(&img, &md, dec)?;
        self.module_order.push((m.clone(), inits.clone()));
        self.mods.push(Module {
            name: m,
            img,
            package,
            is_module,
            imports,
            builtin_inits,
            inits,
            meta,
        });
        Ok(())
    }

    /// The modules, in import order (dependencies first), with what compiling their
    /// initialization functions needs.
    pub fn module_infos(&self) -> Vec<ModuleInfo> {
        let by_name: HashMap<&Name, usize> = self
            .mods
            .iter()
            .enumerate()
            .map(|(i, m)| (&m.name, i))
            .collect();
        let mut decls: Vec<Vec<Name>> = vec![Vec::new(); self.mods.len()];
        for (n, &(m, _)) in &self.index {
            decls[m].push(n.clone());
        }
        // `usesModuleFrom env Lean`: a module of package `Lean` in the import closure.
        let lean = Name::from_dotted("Lean");
        let mut uses_lean = vec![false; self.mods.len()];
        for (i, m) in self.mods.iter().enumerate() {
            uses_lean[i] = m.imports.iter().any(|(n, _)| {
                lean.is_prefix_of(n) || by_name.get(n).is_some_and(|&j| uses_lean[j])
            });
        }
        self.mods
            .iter()
            .enumerate()
            .map(|(i, m)| {
                let mut ds = std::mem::take(&mut decls[i]);
                ds.sort_by_cached_key(|n| n.to_string());
                ModuleInfo {
                    name: m.name.clone(),
                    package: m.package.clone(),
                    is_module: m.is_module,
                    imports: m
                        .imports
                        .iter()
                        .map(|(n, meta)| {
                            let pkg = by_name.get(n).and_then(|&j| self.mods[j].package.clone());
                            (n.clone(), *meta, pkg)
                        })
                        .collect(),
                    decls: ds,
                    inits: m
                        .builtin_inits
                        .iter()
                        .map(|(d, i)| (d.clone(), i.clone(), true))
                        .chain(m.inits.iter().map(|(d, i)| (d.clone(), i.clone(), false)))
                        .collect(),
                    meta: m.meta.clone(),
                    uses_lean: uses_lean[i],
                }
            })
            .collect()
    }

    /// Registers the environment so that stub closures can find it, and returns it.
    pub fn into_env(self) -> Arc<FileEnv> {
        let env = Arc::new(self);
        let i = register_env(env.clone());
        let _ = env.reg.set(i);
        let _ = env.me.set(Arc::downgrade(&env));
        env
    }

    /// The package of the module defining `f`, if `f` is known.
    fn package_of(&self, f: &Name) -> Option<&str> {
        self.index
            .get(f)
            .and_then(|(m, _)| self.mods[*m].package.as_deref())
    }

    /// The number of indexed declarations.
    pub fn num_decls(&self) -> usize {
        self.index.len()
    }

    /// The names of the indexed declarations, in no particular order.
    pub fn decl_names(&self) -> impl Iterator<Item = &Name> {
        self.index.keys()
    }

    /// The IR declaration of `f`.
    pub fn decl(&self, f: &Name) -> Option<Result<Decl, String>> {
        self.index.get(f).map(|&(m, p)| {
            let img = &self.mods[m].img;
            Decoder::new()
                .decl(FileObj { img, ptr: p }, Some(f.clone()))
                .map_err(|e| format!("decoding the IR of {f}: {e}"))
        })
    }

    /// The declarations of the main module, sorted by name.
    pub fn main_module_decls(&self) -> Vec<Name> {
        let main = self.mods.len() - 1;
        let mut v: Vec<Name> = self
            .index
            .iter()
            .filter(|(_, (m, _))| *m == main)
            .map(|(n, _)| n.clone())
            .collect();
        v.sort_by_key(|n| n.to_string());
        v
    }
}

impl crate::jit::JitEnv for FileEnv {
    fn decl(&self, f: &Name) -> Option<Arc<Decl>> {
        match FileEnv::decl(self, f)? {
            Ok(d) => Some(Arc::new(d)),
            Err(e) => crate::interp::throw(e),
        }
    }
}

impl Env for FileEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if let Some(c) = self.codes.read().unwrap().get(&f) {
            return c.clone();
        }
        let name = name_of(f);
        let code = self.index.get(&name).map(|&(m, p)| {
            let img = &self.mods[m].img;
            let decl = Decoder::new()
                .decl(FileObj { img, ptr: p }, Some(name.clone()))
                .unwrap_or_else(|e| {
                    crate::interp::throw(format!("decoding the IR of {name}: {e}"))
                });
            Arc::new(compile(&decl).unwrap_or_else(|e| crate::interp::throw(e)))
        });
        self.codes.write().unwrap().insert(f, code.clone());
        code
    }

    fn symbol_stem(&self, f: &Name) -> String {
        f.mangle(&package_symbol_prefix(self.package_of(f)))
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        self.exports.get(f).cloned()
    }

    fn jit_compile(&self, code: &Code, known: &crate::interp::KnownCodes) {
        if let Some(me) = self.me.get().and_then(|w| w.upgrade()) {
            crate::jit::compile_hot(me, code, known);
        }
    }

    fn extern_boxed(&self, code: &Code) -> Option<usize> {
        let me = self.me.get().and_then(|w| w.upgrade())?;
        crate::jit::compile_extern_boxed(me, code)
    }

    fn stock_links(&self, f: &Name) -> bool {
        self.index
            .get(f)
            .is_some_and(|(m, _)| crate::interp::stock_library_module(&self.mods[*m].name))
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        // `getInitFnNameFor?`: `[builtin_init]` or `[init]` with an initializer (not `IO Unit`).
        let with_fn = |m: &HashMap<Name, Name>| m.get(f).is_some_and(|i| !i.is_anonymous());
        with_fn(&self.builtin_init) || with_fn(&self.init)
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.init.get(f).filter(|i| !i.is_anonymous()).cloned()
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.code(intern(f)).and_then(|c| c.sorry_dep.clone())
    }

    fn start_interpreter(&self) -> bool {
        self.prefer_native
    }

    fn main_returns_uint32(&self) -> bool {
        self.main_returns_uint32
    }

    fn identity(&self) -> (usize, usize) {
        let i = *self.reg.get().expect("FileEnv used before into_env");
        (abi::lean_box(i) as usize, abi::lean_box(0) as usize)
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        let (a, b) = self.identity();
        (a as Obj, b as Obj)
    }
}
