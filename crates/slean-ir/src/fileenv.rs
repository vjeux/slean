//! An interpreter environment read from module files: the IR of a module and of everything it
//! imports, indexed by declaration name and decoded and compiled on first use.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock, RwLock};

use slean_olean::{Image, ModuleData, Ptr};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, compile, intern, name_of};
use crate::decode::{Decoder, View};
use crate::interp::{Env, register_env};
use crate::load::{FileObj, find_module_file};
use crate::name::{Name, package_symbol_prefix};

struct Module {
    img: Image,
    package: Option<String>,
}

pub struct FileEnv {
    mods: Vec<Module>,
    /// Declaration name → (module, `Decl` object).
    index: HashMap<Name, (usize, Ptr)>,
    /// `[init]` declarations → their initializer (anonymous for `IO Unit` initializers).
    init: HashMap<Name, Name>,
    /// Modules in import order (dependencies first), with their `[init]` pairs.
    pub module_order: Vec<(Name, Vec<(Name, Name)>)>,
    main_returns_uint32: bool,
    codes: RwLock<HashMap<FnId, Option<Arc<Code>>>>,
    reg: OnceLock<usize>,
}

fn err<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

/// Whether the type of `main` is `IO UInt32` or `List String → IO UInt32` (`run_main` in
/// `ir_interpreter.cpp`), read from the `ConstantInfo` of `main` in `img`.
fn main_returns_uint32(img: &Image, md: &ModuleData) -> Result<bool, String> {
    for (i, &n) in md.const_names.iter().enumerate() {
        if !img.name_is(n, "main").map_err(|e| e.to_string())? {
            continue;
        }
        let o = |p: Ptr, i: usize| -> Result<Ptr, String> {
            img.obj(p)
                .and_then(|o| o.field(i))
                .map_err(|e| e.to_string())
        };
        // `ConstantInfo.*Info val`, `val.toConstantVal`, `ConstantVal.type`.
        let mut ty = o(o(o(md.constants[i], 0)?, 0)?, 2)?;
        let tag = |p: Ptr| img.obj(p).map(|o| o.tag()).unwrap_or(255);
        // `Expr.forallE` (tag 7): an arrow, take its body.
        if tag(ty) == 7 {
            ty = o(ty, 2)?;
        }
        // `Expr.app` (5) whose argument is `Expr.const` (4) `UInt32`.
        if tag(ty) == 5 {
            let arg = o(ty, 1)?;
            if tag(arg) == 4 {
                return img.name_is(o(arg, 0)?, "UInt32").map_err(|e| e.to_string());
            }
        }
        return Ok(false);
    }
    Ok(false)
}

impl FileEnv {
    /// Loads the IR of the module in `main` (an `.olean` of a non-module file, or a module's
    /// `.ir`) and of all its imports found under `search_path`.
    pub fn open(main: &Path, search_path: &[PathBuf]) -> Result<FileEnv, String> {
        let main_is_ir = main.extension().is_some_and(|e| e == "ir");
        let main_img = if main_is_ir {
            Image::open_chain(&[main.with_extension("ir.sig"), main.to_path_buf()])
        } else {
            Image::open_chain(&[main])
        }
        .map_err(err(main))?;
        let main_md = ModuleData::read(&main_img, main_img.root()).map_err(err(main))?;
        let main_u32 = main_returns_uint32(&main_img, &main_md).map_err(err(main))?;
        // A module-system file keeps its full IR in the `.ir` next to its `.olean`.
        let (main_img, main_md) = if !main_is_ir && main_md.is_module {
            let ir = main.with_extension("ir");
            let img =
                Image::open_chain(&[ir.with_extension("ir.sig"), ir.clone()]).map_err(err(&ir))?;
            let md = ModuleData::read(&img, img.root()).map_err(err(&ir))?;
            (img, md)
        } else {
            (main_img, main_md)
        };

        let mut env = FileEnv {
            mods: Vec::new(),
            index: HashMap::new(),
            init: HashMap::new(),
            module_order: Vec::new(),
            main_returns_uint32: main_u32,
            codes: RwLock::new(HashMap::new()),
            reg: OnceLock::new(),
        };
        let mut dec = Decoder::new();
        let mut seen = HashSet::new();
        // Imports first (depth-first, dependencies before dependents), then the main module.
        let imports = Self::imports(&main_img, &main_md, &mut dec)?;
        for m in imports {
            env.load_module(&m, search_path, &mut seen, &mut dec)?;
        }
        env.add_module(Name::from_dotted("_main"), main_img, &mut dec)?;
        Ok(env)
    }

    fn imports(img: &Image, md: &ModuleData, dec: &mut Decoder) -> Result<Vec<Name>, String> {
        md.imports
            .iter()
            .map(|i| {
                dec.name(FileObj { img, ptr: i.module })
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
        let (img, path) = if let Some(ir) = find_module_file(search_path, m, "ir") {
            let img =
                Image::open_chain(&[ir.with_extension("ir.sig"), ir.clone()]).map_err(err(&ir))?;
            (img, ir)
        } else if let Some(olean) = find_module_file(search_path, m, "olean") {
            (Image::open_chain(&[&olean]).map_err(err(&olean))?, olean)
        } else {
            return Err(format!("module {m} not found in the search path"));
        };
        let md = ModuleData::read(&img, img.root()).map_err(err(&path))?;
        for i in Self::imports(&img, &md, dec)? {
            self.load_module(&i, search_path, seen, dec)?;
        }
        self.add_module(m.clone(), img, dec)
    }

    fn add_module(&mut self, m: Name, img: Image, dec: &mut Decoder) -> Result<(), String> {
        let md = ModuleData::read(&img, img.root()).map_err(|e| e.to_string())?;
        let idx = self.mods.len();
        let entries = |ext: &str| -> Result<Vec<Ptr>, String> {
            match md.entries_of(&img, ext).map_err(|e| e.to_string())? {
                Some(arr) => Ok(img.array(arr).map_err(|e| e.to_string())?.collect()),
                None => Ok(Vec::new()),
            }
        };
        for p in entries("Lean.IR.declMapExt")? {
            let o = FileObj { img: &img, ptr: p };
            let name = dec
                .name(o.field(0).map_err(|e| e.to_string())?)
                .map_err(|e| e.to_string())?;
            self.index.insert(name, (idx, p));
        }
        let mut inits = Vec::new();
        for p in entries("Lean.regularInitAttr")? {
            let o = FileObj { img: &img, ptr: p };
            let f = |i| -> Result<Name, String> {
                let fo = o.field(i).map_err(|e| e.to_string())?;
                Decoder::new().name(fo).map_err(|e| e.to_string())
            };
            let (d, i) = (f(0)?, f(1)?);
            self.init.insert(d.clone(), i.clone());
            inits.push((d, i));
        }
        let mut package = None;
        if let Some(&p) = entries("Lean.modPkgExt")?.first() {
            let o = FileObj { img: &img, ptr: p };
            if !o.is_scalar() {
                package = Some(
                    o.field(0)
                        .and_then(|s| s.string())
                        .map_err(|e| e.to_string())?,
                );
            }
        }
        self.module_order.push((m, inits));
        self.mods.push(Module { img, package });
        Ok(())
    }

    /// Registers the environment so that stub closures can find it, and returns it.
    pub fn into_env(self) -> Arc<FileEnv> {
        let env = Arc::new(self);
        let i = register_env(env.clone());
        let _ = env.reg.set(i);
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
                .decl(FileObj { img, ptr: p })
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

    fn export_name(&self, _f: &Name) -> Option<String> {
        None
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        self.init.contains_key(f)
    }

    fn regular_init_fn_name(&self, f: &Name) -> Option<Name> {
        self.init.get(f).filter(|i| !i.is_anonymous()).cloned()
    }

    fn sorry_dep(&self, f: &Name) -> Option<Name> {
        self.code(intern(f)).and_then(|c| c.sorry_dep.clone())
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
