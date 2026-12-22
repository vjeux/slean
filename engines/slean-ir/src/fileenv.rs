//! An interpreter environment read from module files: the IR of a module and of everything it
//! imports, indexed by declaration name and decoded and compiled on first use.
//!
//! Besides the IR (`.ir` for module-system modules, else the `.olean`), each module's `.olean`
//! provides the `[builtin_init]` and `[export]` attributes the interpreter consults, read once a
//! declaration of the module is asked about.

mod linked;

use crate::code::FxSet;
use linked::Linked;
use slean_base::sync::{Arc, OnceLock, RwLock};
use std::path::{Path, PathBuf};

use slean_olean::{Image, ModuleData, Ptr};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, FxMap, Scope, compile, intern, intern_in, name_of};
use crate::decode::{Decoder, View};
use crate::facts::DeclFacts;
use crate::init_order::{Init, Places};
use crate::interp::{Env, register_env, type_returns_uint32};
use crate::load::{FileObj, find_module_file};
use crate::name::{Comp, Name, package_symbol_prefix};
use crate::packobj::{PackObj, PackSrc};
use crate::types::Decl;
use slean_pack::format::Ref;

/// Where a module's files are looked for: the directories, in order. A search path is the same for every
/// module. A build knows each module's own package, and so its one directory: two packages may each
/// have a module of one name (an executable's root is `Main` by default), and a package's directory may
/// hold what is left of a module it no longer has.
pub trait ModuleDirs {
    fn of(&self, m: &Name) -> &[PathBuf];
}

impl<T: AsRef<[PathBuf]> + ?Sized> ModuleDirs for T {
    fn of(&self, _: &Name) -> &[PathBuf] {
        self.as_ref()
    }
}

/// spec 017 FR54: the pack holding module `m`, as every reader finds it (`slean_pack::held::find`:
/// the module's own, its last build's, before its package's), and its row: the first search-path
/// directory's that has one, opened by `open`.
fn held_by_pack(
    search_path: &[PathBuf],
    m: &Name,
    open: &mut dyn FnMut(&Path) -> Option<Arc<PackSrc>>,
) -> Option<(Arc<PackSrc>, u32)> {
    let key = module_key_of(m);
    search_path.iter().find_map(|dir| {
        let held = slean_pack::held::find_unobserved(dir, &key)?;
        let src = open(held.path())?;
        let row = src.module_row(m)?;
        Some((src, row))
    })
}

/// The key of module `m` ([`slean_base::modname`]), which names its files and its row in a pack.
pub(crate) fn module_key_of(m: &Name) -> String {
    let comp = |c: &Comp| match c {
        Comp::Str(s) => s.to_string(),
        Comp::Num(k) => k.to_string(),
    };
    slean_base::modname::join(&m.comps().iter().map(comp).collect::<Vec<_>>())
}

struct Module {
    name: Name,
    /// Its IR (or `.olean`) image, shared by every environment of the process that loads the same
    /// file ([`shared_image`]), or the pack holding it (spec 017 FR54).
    img: Src,
    /// Its `.olean`, for the attributes its IR file does not hold ([`Module::attrs`]).
    olean: Olean,
    package: Option<String>,
    /// A module-system file (`module` header), as the IR's module data says (the `.olean`'s, read
    /// with the attributes, is the one [`FileEnv::module_infos`] reports).
    is_module_ir: bool,
    /// Imports, with their `meta` flag.
    imports: Vec<(Name, bool)>,
    /// `[init]` pairs, in attribute order (anonymous initializer: an `IO Unit` initialization
    /// function).
    inits: Vec<(Name, Name)>,
    /// `Lean.IR.declMapExt`'s entries (`Decl` objects), sorted by `Name.quickLt` of their names as
    /// Lean writes them.
    decls: Vec<At>,
    /// The attributes its `.olean` holds, read once a declaration of the module is asked about.
    attrs: OnceLock<Result<Attrs, String>>,
    /// spec 047 FR1: its constants, read from its `.olean` once a declaration's facts are asked
    /// for.
    kernel: OnceLock<Result<Kernel, String>>,
}

/// A module's constants (its `.olean`'s): the image (`None`: the module's own open one), and each
/// constant's name and `ConstantInfo` by the hash of the name (the hash Lean caches in the name
/// object, so no name is decoded to index them).
#[derive(Default)]
struct Kernel {
    img: Option<Image>,
    names: Vec<Ptr>,
    consts: Vec<Ptr>,
    by_hash: FxMap<u64, Vec<u32>>,
}

/// Where a module's `.olean` is.
enum Olean {
    /// The module has none (its IR file's module data stands in).
    Missing,
    /// Not opened until the attributes are read.
    Path(PathBuf),
    Open(Image),
    /// Module `row` of a pack: its first data part (spec 017 FR54).
    Pack(Arc<PackSrc>, u32),
}

/// Where a module's objects are: its files' image, or a pack's rows (module `row` of it: spec
/// 017 FR54).
enum Src {
    Image(Arc<Image>),
    Pack(Arc<PackSrc>, u32),
}

/// An object of a module's source: a pointer into its image, or a reference of its pack's rows.
#[derive(Clone, Copy)]
enum At {
    Ptr(Ptr),
    Row(Ref),
}

/// An object of either source, for the decoder.
#[derive(Clone, Copy)]
enum AnyObj<'a> {
    File(FileObj<'a>),
    Pack(PackObj<'a>),
}

impl View for AnyObj<'_> {
    fn is_scalar(self) -> bool {
        match self {
            AnyObj::File(o) => o.is_scalar(),
            AnyObj::Pack(o) => o.is_scalar(),
        }
    }
    fn unbox(self) -> usize {
        match self {
            AnyObj::File(o) => o.unbox(),
            AnyObj::Pack(o) => o.unbox(),
        }
    }
    fn addr(self) -> usize {
        match self {
            AnyObj::File(o) => o.addr(),
            AnyObj::Pack(o) => o.addr(),
        }
    }
    fn tag(self) -> crate::decode::Result<u8> {
        match self {
            AnyObj::File(o) => o.tag(),
            AnyObj::Pack(o) => o.tag(),
        }
    }
    fn num_objs(self) -> crate::decode::Result<usize> {
        match self {
            AnyObj::File(o) => o.num_objs(),
            AnyObj::Pack(o) => o.num_objs(),
        }
    }
    fn field(self, i: usize) -> crate::decode::Result<Self> {
        match self {
            AnyObj::File(o) => o.field(i).map(AnyObj::File),
            AnyObj::Pack(o) => o.field(i).map(AnyObj::Pack),
        }
    }
    fn ctor_u8(self, offset: usize) -> crate::decode::Result<u8> {
        match self {
            AnyObj::File(o) => o.ctor_u8(offset),
            AnyObj::Pack(o) => o.ctor_u8(offset),
        }
    }
    fn string(self) -> crate::decode::Result<String> {
        match self {
            AnyObj::File(o) => o.string(),
            AnyObj::Pack(o) => o.string(),
        }
    }
    fn str_eq(self, s: &str) -> bool {
        match self {
            AnyObj::File(o) => o.str_eq(s),
            AnyObj::Pack(o) => o.str_eq(s),
        }
    }
    fn mpz_limbs(self) -> crate::decode::Result<Vec<u64>> {
        match self {
            AnyObj::File(o) => o.mpz_limbs(),
            AnyObj::Pack(o) => o.mpz_limbs(),
        }
    }
    fn array(self) -> crate::decode::Result<Vec<Self>> {
        match self {
            AnyObj::File(o) => Ok(o.array()?.into_iter().map(AnyObj::File).collect()),
            AnyObj::Pack(o) => Ok(o.array()?.into_iter().map(AnyObj::Pack).collect()),
        }
    }
}

impl AnyObj<'_> {
    /// Where this object is in its source.
    fn at(self) -> At {
        match self {
            AnyObj::File(o) => At::Ptr(o.ptr),
            AnyObj::Pack(o) => At::Row(o.r),
        }
    }
}

impl Src {
    /// `f` of the object `at` of this source.
    fn with<R>(&self, at: At, f: impl FnOnce(AnyObj<'_>) -> R) -> Result<R, String> {
        match (self, at) {
            (Src::Image(img), At::Ptr(ptr)) => Ok(f(AnyObj::File(FileObj { img, ptr }))),
            (Src::Pack(src, _), At::Row(r)) => {
                let (tt, values) = src.views()?;
                Ok(f(AnyObj::Pack(PackObj {
                    src,
                    tt: &tt,
                    values: &values,
                    r,
                })))
            }
            _ => Err("an object of another source".into()),
        }
    }

    /// `f` of this source's module data: its image's root, or its pack's IR part.
    fn with_md<R>(&self, f: impl FnOnce(Md<'_>) -> Result<R, String>) -> Result<R, String> {
        match self {
            Src::Image(img) => {
                let md = ModuleData::read(img, img.root()).map_err(|e| e.to_string())?;
                f(Md::File(img, &md))
            }
            Src::Pack(src, row) => {
                let part = src
                    .ir_part(*row)
                    .ok_or_else(|| format!("{}: module {row} has no part", src.path.display()))?;
                let (tt, values) = src.views()?;
                f(Md::Pack(
                    PackObj {
                        src,
                        tt: &tt,
                        values: &values,
                        r: Ref::Value(part.entries),
                    },
                    part,
                ))
            }
        }
    }
}

/// A module's data: an image's `ModuleData`, or a pack's part (its `entries` value row viewed,
/// for the other rows of the pack).
enum Md<'a> {
    File(&'a Image, &'a ModuleData),
    Pack(PackObj<'a>, &'a slean_pack::adapter::PartInfo),
}

impl Md<'_> {
    fn is_module(&self) -> bool {
        match self {
            Md::File(_, md) => md.is_module,
            Md::Pack(_, part) => part.is_module,
        }
    }

    /// The entries of extension `ext` (dotted): under its name, or under the name Lean gives a
    /// `private` declaration (`ext_entries`).
    fn entries(&self, ext: &str) -> Result<Vec<At>, String> {
        match self {
            Md::File(img, md) => Ok(entries(img, md, ext)?.into_iter().map(At::Ptr).collect()),
            Md::Pack(o, _) => {
                let want: Vec<&str> = ext.split('.').collect();
                for pair in o.array().map_err(|e| e.to_string())? {
                    let name = pair.field(0).map_err(|e| e.to_string())?;
                    let comps = crate::decode::Decoder::new()
                        .name(name)
                        .map_err(|e| e.to_string())?;
                    let strs: Option<Vec<String>> = comps
                        .comps()
                        .iter()
                        .map(|c| match c {
                            Comp::Str(s) => Some(s.to_string()),
                            Comp::Num(_) => None,
                        })
                        .collect();
                    let cs = comps.comps();
                    let exact = strs.as_ref().is_some_and(|s| *s == want);
                    let private = matches!(cs.first(), Some(Comp::Str(s)) if &**s == "_private")
                        && cs.len() > want.len() + 1
                        && matches!(cs[cs.len() - want.len() - 1], Comp::Num(_))
                        && cs[cs.len() - want.len()..]
                            .iter()
                            .zip(&want)
                            .all(|(c, w)| matches!(c, Comp::Str(s) if &**s == *w));
                    if exact || private {
                        let arr = pair.field(1).map_err(|e| e.to_string())?;
                        return Ok(arr
                            .array()
                            .map_err(|e| e.to_string())?
                            .into_iter()
                            .map(|e| AnyObj::Pack(e).at())
                            .collect());
                    }
                }
                Ok(Vec::new())
            }
        }
    }

    /// `f` of the object `at` of this module data's source.
    fn obj<R>(&self, at: At, f: impl FnOnce(AnyObj<'_>) -> R) -> Result<R, String> {
        match (self, at) {
            (Md::File(img, _), At::Ptr(ptr)) => Ok(f(AnyObj::File(FileObj { img, ptr }))),
            (Md::Pack(o, _), At::Row(r)) => Ok(f(AnyObj::Pack(PackObj { r, ..*o }))),
            _ => Err("an object of another source".into()),
        }
    }

    /// Whether `f` is one of the constants listed, and one of the names listed beside them
    /// (`extraConstNames`).
    fn names(&self, f: &Name) -> Result<(bool, bool), String> {
        match self {
            Md::File(img, md) => {
                let is = |&ptr: &Ptr| name_obj_is(FileObj { img, ptr }, f);
                let of = |names: &[Ptr]| names.iter().any(is);
                Ok((of(&md.const_names), of(&md.extra_const_names)))
            }
            Md::Pack(o, part) => o.src.names(part, f),
        }
    }

    /// The `(Name × Name)` entries of a parametric attribute.
    fn name_pairs(&self, ext: &str, dec: &mut Decoder) -> Result<Vec<(Name, Name)>, String> {
        let mut out = Vec::new();
        for at in self.entries(ext)? {
            out.push(self.obj(at, |o| -> Result<(Name, Name), String> {
                let mut f = |i| -> Result<Name, String> {
                    dec.name(o.field(i).map_err(|e| e.to_string())?)
                        .map_err(|e| e.to_string())
                };
                Ok((f(0)?, f(1)?))
            })??);
        }
        Ok(out)
    }

    /// Imports, with their `meta` flag.
    fn imports_with_meta(&self, dec: &mut Decoder) -> Result<Vec<(Name, bool)>, String> {
        match self {
            Md::File(img, md) => FileEnv::imports_with_meta(img, md, dec),
            Md::Pack(o, part) => {
                let arr = PackObj {
                    r: Ref::Value(part.imports),
                    ..*o
                };
                arr.array()
                    .map_err(|e| e.to_string())?
                    .into_iter()
                    .map(|i| -> Result<(Name, bool), String> {
                        let n = dec
                            .name(i.field(0).map_err(|e| e.to_string())?)
                            .map_err(|e| e.to_string())?;
                        // `Import`: the module, then `importAll`, `isExported`, `isMeta`.
                        let meta = i.ctor_u8(8 + 2).map_err(|e| e.to_string())? != 0;
                        Ok((n, meta))
                    })
                    .collect()
            }
        }
    }
}

/// The attributes of a module's declarations that its `.olean` holds. Lean reads a declaration's
/// attribute from the entries of the module that declares it (`ParametricAttribute.getParam?`,
/// `TagDeclarationExtension.isTagged`: `getModuleIdxFor?`, then that module's entries), so a query
/// about a declaration reads its own module's, and the others are never read (spec 015 FR34: a
/// plugin shim of four functions read every module of `Lean`'s closure).
#[derive(Default)]
struct Attrs {
    /// The `.olean`'s module-system flag.
    is_module: Option<bool>,
    /// `[builtin_init]` pairs, in attribute order.
    builtin_inits: Vec<(Name, Name)>,
    builtin_init: FxMap<Name, Name>,
    /// `[export]` names.
    exports: FxMap<Name, String>,
    /// Declarations marked `meta` (`Lean.metaExt`).
    meta: FxSet<Name>,
    /// The `.olean` they were read from, when not a pack ([`FileEnv::files`]).
    file: Option<(PathBuf, Option<FileId>)>,
}

impl Module {
    /// Its files' image (a test's: a module read from files).
    #[cfg(test)]
    fn image(&self) -> &Arc<Image> {
        match &self.img {
            Src::Image(img) => img,
            Src::Pack(..) => panic!("a module read from a pack"),
        }
    }

    /// The names of its declarations, decoded, in its order (a name it declares twice, twice).
    fn decl_names(&self, dec: &mut Decoder) -> Result<Vec<Name>, String> {
        self.decls
            .iter()
            .map(|&p| {
                self.img
                    .with(p, |o| o.field(0).and_then(|n| dec.name(n)))?
                    .map_err(|e| format!("{}: {e}", self.name))
            })
            .collect()
    }

    /// [`Attrs`], read at first use.
    fn attrs(&self) -> Result<&Attrs, String> {
        self.attrs
            .get_or_init(|| self.read_attrs())
            .as_ref()
            .map_err(Clone::clone)
    }

    fn kernel(&self) -> Result<&Kernel, String> {
        self.kernel
            .get_or_init(|| self.read_kernel())
            .as_ref()
            .map_err(Clone::clone)
    }

    fn read_kernel(&self) -> Result<Kernel, String> {
        let opened = match &self.olean {
            // A pack finds its constants through its own index (`PackSrc::kernel_facts`).
            Olean::Missing | Olean::Pack(..) => return Ok(Kernel::default()),
            Olean::Open(_) => None,
            // A module of the module system exports only some definitions' values in its
            // `.olean` (the others as opaque); its `.olean.private` part holds every constant
            // as declared.
            Olean::Path(p) => Some(Image::open_module(p).map_err(err(p))?),
        };
        let o = match (&opened, &self.olean) {
            (Some(img), _) | (None, Olean::Open(img)) => img,
            _ => return Ok(Kernel::default()),
        };
        let m = &self.name;
        let md = ModuleData::read(o, o.root()).map_err(|e| format!("{m}: {e}"))?;
        let mut by_hash: FxMap<u64, Vec<u32>> =
            FxMap::with_capacity_and_hasher(md.const_names.len(), Default::default());
        for (i, &n) in md.const_names.iter().enumerate() {
            let h = name_obj_hash(AnyObj::File(FileObj { img: o, ptr: n }))?;
            by_hash.entry(h).or_default().push(i as u32);
        }
        Ok(Kernel {
            img: opened,
            names: md.const_names,
            consts: md.constants,
            by_hash,
        })
    }

    /// spec 047 FR1: the facts the kernel type of the module's constant `f` gives its IR
    /// declaration of `arity` parameters.
    fn kernel_facts(&self, f: &Name, arity: usize) -> Result<Option<DeclFacts>, String> {
        if let Olean::Pack(src, row) = &self.olean {
            return src.kernel_facts(f, arity, (*row != linked::WHOLE).then_some(*row));
        }
        let r = self.with_constant(f, |ci| {
            let mut dec = Decoder::new();
            crate::facts::constant_type(ci).and_then(|ty| {
                crate::facts::decl_facts(&mut crate::facts::Objs::new(&mut dec), f, ty, arity)
            })
        })?;
        Ok(r.flatten())
    }

    /// `k` of the `ConstantInfo` of the module's constant `f` in its `.olean`; `None` without one.
    fn with_constant<T>(
        &self,
        f: &Name,
        k: impl FnOnce(FileObj<'_>) -> Result<T, crate::decode::DecodeError>,
    ) -> Result<Option<T>, String> {
        let kernel = self.kernel()?;
        let img = match (&kernel.img, &self.olean) {
            (Some(img), _) | (None, Olean::Open(img)) => img,
            _ => return Ok(None),
        };
        for &i in kernel.by_hash.get(&f.lean_hash()).into_iter().flatten() {
            let name = FileObj {
                img,
                ptr: kernel.names[i as usize],
            };
            if !name_obj_is(name, f) {
                continue;
            }
            let ci = FileObj {
                img,
                ptr: kernel.consts[i as usize],
            };
            return k(ci)
                .map(Some)
                .map_err(|e| format!("{}: {f}: {e}", self.name));
        }
        Ok(None)
    }

    fn read_attrs(&self) -> Result<Attrs, String> {
        // (what the file is just before it is read)
        let file = match &self.olean {
            Olean::Path(p) => Some((p.clone(), file_id(p))),
            _ => None,
        };
        let mut attrs = self.with_olean(false, Self::attrs_in)?.unwrap_or_default();
        attrs.file = file;
        Ok(attrs)
    }

    /// `k` of the module data of the module's `.olean`: of its first part, or with `whole` of its
    /// last, which holds what a module of the module system does not export too. `None` without an
    /// `.olean`.
    fn with_olean<T>(
        &self,
        whole: bool,
        k: impl FnOnce(&Md<'_>) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let opened;
        let o = match &self.olean {
            Olean::Missing => return Ok(None),
            Olean::Open(img) => img,
            Olean::Path(p) => {
                opened = if whole {
                    Image::open_module(p)
                } else {
                    Image::open_chain(&[p])
                }
                .map_err(err(p))?;
                &opened
            }
            Olean::Pack(src, row) => {
                let part = if whole {
                    src.whole_part(*row)
                } else {
                    src.olean_part(*row)
                }
                .ok_or_else(|| format!("{}: no data part", self.name))?;
                let (tt, values) = src.views()?;
                let md = Md::Pack(
                    PackObj {
                        src,
                        tt: &tt,
                        values: &values,
                        r: Ref::Value(part.entries),
                    },
                    part,
                );
                return k(&md).map(Some);
            }
        };
        let m = &self.name;
        let omd = ModuleData::read(o, o.root()).map_err(|e| format!("{m}: {e}"))?;
        k(&Md::File(o, &omd)).map(Some)
    }

    /// The attributes in the module data `md` (its `.olean`'s).
    fn attrs_in(md: &Md<'_>) -> Result<Attrs, String> {
        let mut dec = Decoder::new();
        let mut a = Attrs {
            is_module: Some(md.is_module()),
            ..Attrs::default()
        };
        for (d, i) in md.name_pairs("Lean.builtinInitAttr", &mut dec)? {
            a.builtin_init.insert(d.clone(), i.clone());
            a.builtin_inits.push((d, i));
        }
        for (d, e) in md.name_pairs("Lean.exportAttr", &mut dec)? {
            a.exports
                .insert(d, e.last_str().unwrap_or_default().to_string());
        }
        for at in md.entries("Lean.metaExt")? {
            a.meta
                .insert(md.obj(at, |o| dec.name(o))?.map_err(|e| e.to_string())?);
        }
        Ok(a)
    }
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
    /// Its `[builtin_init]` then its `[init]` declarations, each kind in its attribute's order.
    pub inits: Vec<Init>,
    pub meta: FxSet<Name>,
    /// Whether the module's imports include a module of package `Lean` (`usesModuleFrom`).
    pub uses_lean: bool,
}

/// A module's declaration names, sorted by name, each once.
fn sorted_decls(mut ds: Vec<Name>) -> Vec<Name> {
    ds.sort_by_cached_key(|n| n.to_string());
    ds.dedup();
    ds
}

pub struct FileEnv {
    mods: Vec<Module>,
    /// Every module's declarations by the hash of their names (`Name.hash`, cached in each name
    /// object): (hash, module, entry index in its `decls`), sorted, modules in load order within a
    /// hash. A name is looked up by its hash and only the names of equal hash are compared, so no
    /// declaration's name is decoded to index it (spec 015 FR34: decoding and hashing `Lean`'s
    /// 180,000 names was most of a plugin shim's time).
    by_hash: Vec<(u64, u32, u32)>,
    /// `[init]` declarations → their initializer (anonymous for `IO Unit` initializers).
    init: FxMap<Name, Name>,
    /// Modules in import order (dependencies first), with their `[init]` pairs.
    pub module_order: Vec<(Name, Vec<(Name, Name)>)>,
    main_returns_uint32: bool,
    prefer_native: bool,
    codes: RwLock<FxMap<FnId, Option<Arc<Code>>>>,
    /// spec 047 FR1: the declarations' kernel type facts, as asked for.
    facts: RwLock<FxMap<Name, Option<Arc<DeclFacts>>>>,
    /// The declarations decoded so far: the compiler and the facts read each callee's many times.
    decoded: RwLock<FxMap<Name, Option<Arc<Decl>>>>,
    reg: OnceLock<usize>,
    /// This environment, once shared ([`FileEnv::into_env`]): for compiling code just in time.
    me: OnceLock<std::sync::Weak<FileEnv>>,
    /// spec 015 FR55: every pack the loading walk opened, held for this environment's life: the
    /// walk looks a module up in each package pack of a directory in turn, and a pack it only
    /// looked in, held by nothing, left the process's eight kept packs as other walks went on, so
    /// that each module looked it up again (compfiles' 121 parallel `:c.o` jobs opened each of
    /// their ten dependencies' packs 5,548 times, 139 s of the build's time).
    packs: FxMap<PathBuf, Arc<PackSrc>>,
    /// The other files the modules' IR was read from ([`FileEnv::rebuilt`]).
    files: Files,
    /// spec 015 FR77: what makes it a loaded library's.
    library: Option<Box<Linked>>,
}

/// Whether the `main` of the module whose `.olean` is `o` returns `IO UInt32`; `None` when it has
/// no `main`.
fn olean_main_returns_uint32(o: &Image) -> Result<Option<bool>, String> {
    let md = ModuleData::read(o, o.root()).map_err(|e| e.to_string())?;
    for (i, &n) in md.const_names.iter().enumerate() {
        if o.name_is(n, "main").map_err(|e| e.to_string())? {
            return type_returns_uint32(FileObj {
                img: o,
                ptr: md.constants[i],
            })
            .map(Some)
            .map_err(|e| e.to_string());
        }
    }
    Ok(None)
}

fn err<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

pub(crate) fn open_ir(ir: &Path) -> Result<Image, String> {
    Image::open_chain(&[ir.with_extension("ir.sig"), ir.to_path_buf()]).map_err(err(ir))
}

/// What identifies a file's contents between two opens: its device, inode, size and modification
/// time; `None` for a path that is not a file (a region archive's part).
pub(crate) fn file_id(path: &Path) -> Option<FileId> {
    #[cfg(unix)]
    use std::os::unix::fs::MetadataExt;
    let m = std::fs::metadata(path).ok()?;
    #[cfg(unix)]
    let (dev, ino) = (m.dev(), m.ino());
    #[cfg(not(unix))]
    let (dev, ino) = (0, 0);
    Some((dev, ino, m.len(), m.modified().ok()?))
}

/// [`file_id`]'s answer.
type FileId = (u64, u64, u64, std::time::SystemTime);

/// Files and what each was ([`file_id`]).
type Files = Vec<(PathBuf, Option<FileId>)>;

/// The image of the files `paths` (a chain [`Image::open_chain`] opens), opened once for every
/// environment of the process that holds it at the same time (spec 035 FR10: Lake links a
/// package's executables at once, each shim opening `Lean`'s 2,600 IR files, 350 MB mapped and
/// read once per executable), outside the lock of the images (spec 015 FR55). An image is kept
/// while an environment holds it, and opened again once a file of it changed (a rebuilt module).
/// What each file was just before goes to `files`.
fn shared_image(
    paths: &[PathBuf],
    files: &mut Files,
    open: impl FnOnce() -> Result<Image, String>,
) -> Result<Arc<Image>, String> {
    type Id = Vec<Option<FileId>>;
    static IMAGES: crate::open_cache::OpenCache<Vec<PathBuf>, Id, Image> =
        crate::open_cache::OpenCache::new(0);
    let id: Id = paths.iter().map(|p| file_id(p)).collect();
    files.extend(paths.iter().cloned().zip(id.iter().copied()));
    // A part that is no file (read out of an archive) has no identity to check: not shared.
    if id.iter().any(Option::is_none) {
        return open().map(Arc::new);
    }
    IMAGES.get_or_open(paths.to_vec(), id, open)
}

/// [`open_ir`] through [`shared_image`].
fn open_ir_shared(ir: &Path, files: &mut Files) -> Result<Arc<Image>, String> {
    let paths = [ir.with_extension("ir.sig"), ir.to_path_buf()];
    shared_image(&paths, files, || open_ir(ir))
}

/// The entries of extension `ext` of the module data in `img`.
pub(crate) fn entries(img: &Image, md: &ModuleData, ext: &str) -> Result<Vec<Ptr>, String> {
    match crate::load::ext_entries(img, md, ext).map_err(|e| e.to_string())? {
        Some(arr) => Ok(img.array(arr).map_err(|e| e.to_string())?.collect()),
        None => Ok(Vec::new()),
    }
}

/// The hash Lean caches in the name object `name` (`Name.hash`: the scalar field after the two
/// object fields of `str` and `num`; 1723 for `anonymous`).
fn name_obj_hash(name: AnyObj<'_>) -> Result<u64, String> {
    if name.is_scalar() {
        return Ok(1723);
    }
    match name {
        AnyObj::File(name) => name
            .img
            .obj(name.ptr)
            .and_then(|o| o.scalar_u64(0))
            .map_err(|e| e.to_string()),
        AnyObj::Pack(name) => name.name_obj_hash().map_err(|e| e.to_string()),
    }
}

/// Whether the name object `o` is `n`, compared component by component from the last, without
/// decoding it.
fn name_obj_is<V: View>(mut o: V, n: &Name) -> bool {
    for c in n.comps().iter().rev() {
        if o.is_scalar() {
            return false;
        }
        let (Ok(tag), Ok(v)) = (o.tag(), o.field(1)) else {
            return false;
        };
        let same = match (tag, c) {
            (1, Comp::Str(s)) => v.str_eq(s),
            (2, Comp::Num(k)) if v.is_scalar() => v.unbox() as u64 == *k,
            (2, Comp::Num(k)) => v.mpz_limbs().is_ok_and(|l| l == [*k]),
            _ => false,
        };
        if !same {
            return false;
        }
        match o.field(0) {
            Ok(p) => o = p,
            Err(_) => return false,
        }
    }
    o.is_scalar() && o.unbox() == 0
}

impl FileEnv {
    /// Loads the IR of the modules `roots` and of all their imports, each found where `dirs` says.
    pub fn open_modules(
        roots: &[Name],
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<FileEnv, String> {
        let mut env = FileEnv::empty();
        let mut dec = Decoder::new();
        let mut seen = FxSet::default();
        for m in roots {
            env.load_module(m, dirs, &mut seen, &mut dec)?;
        }
        env.by_hash.sort_unstable();
        Ok(env)
    }

    /// spec 017 DEC-10: [`FileEnv::open_modules`] for an executable's root module `root` (loaded
    /// last, after its imports), with whether its `main` returns `IO UInt32`: from its `.olean`, or
    /// the pack holding it.
    pub fn open_executable(
        root: &Name,
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<FileEnv, String> {
        let mut env = FileEnv::open_modules(std::slice::from_ref(root), dirs)?;
        let m = env
            .mods
            .last()
            .ok_or_else(|| format!("module {root} not found"))?;
        let returns = match &m.olean {
            Olean::Pack(src, row) => src.main_returns_uint32(*row)?,
            Olean::Path(p) => {
                let o = Image::open_chain(&[p]).map_err(err(p))?;
                olean_main_returns_uint32(&o).map_err(err(p))?
            }
            Olean::Open(o) => olean_main_returns_uint32(o).map_err(|e| format!("{root}: {e}"))?,
            Olean::Missing => None,
        };
        env.main_returns_uint32 = returns.unwrap_or(false);
        Ok(env)
    }

    /// Whether `search_path` has the module `m`, as [`FileEnv::open_modules`] finds it: its `.ir`
    /// or `.olean`, or a pack holding it (spec 017 FR54: a release's Lean core).
    pub fn has_module(search_path: &[PathBuf], m: &Name) -> bool {
        find_module_file(search_path, m, "ir").is_some()
            || find_module_file(search_path, m, "olean").is_some()
            || held_by_pack(search_path, m, &mut |p| PackSrc::open(p).ok()).is_some()
    }

    fn empty() -> FileEnv {
        FileEnv {
            mods: Vec::new(),
            by_hash: Vec::new(),
            init: FxMap::default(),
            module_order: Vec::new(),
            main_returns_uint32: false,
            prefer_native: true,
            codes: RwLock::new(FxMap::default()),
            facts: RwLock::new(FxMap::default()),
            decoded: RwLock::new(FxMap::default()),
            reg: OnceLock::new(),
            me: OnceLock::new(),
            packs: FxMap::default(),
            files: Vec::new(),
            library: None,
        }
    }

    /// spec 015 FR7: a file this environment read a module from (its IR, or its attributes) that
    /// is another now: the module was built again since. The environment keeps what it read, which
    /// is no longer what the module's hashes on disk are of.
    pub fn rebuilt(&self) -> Option<&Path> {
        let same_pack = |p: &Path, src: &PackSrc| {
            PackSrc::open(p).is_ok_and(|now| now.content_id() == src.content_id())
        };
        let packs = self.packs.iter().map(|(p, src)| (p, same_pack(p, src)));
        let attrs = self.mods.iter().filter_map(|m| {
            let a = m.attrs.get()?.as_ref().ok()?;
            a.file.as_ref()
        });
        let files = self.files.iter().chain(attrs);
        packs
            .chain(files.map(|(p, id)| (p, file_id(p) == *id)))
            .find(|(_, same)| !same)
            .map(|(p, _)| p.as_path())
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
        if let Some(o) = &olean_img
            && let Some(r) = olean_main_returns_uint32(o).map_err(err(main))?
        {
            env.main_returns_uint32 = r;
        }
        let md = ModuleData::read(&ir_img, ir_img.root()).map_err(err(main))?;
        let mut seen = FxSet::default();
        // Imports first (depth-first, dependencies before dependents), then the main module.
        for m in Self::imports(&ir_img, &md, &mut dec)? {
            env.load_module(&m, search_path, &mut seen, &mut dec)?;
        }
        let olean = match olean_img {
            Some(o) => Olean::Open(o),
            None => Olean::Missing,
        };
        env.add_module(
            Name::from_dotted("_main"),
            Src::Image(Arc::new(ir_img)),
            olean,
            &mut dec,
        )?;
        env.by_hash.sort_unstable();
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
        dirs: &(impl ModuleDirs + ?Sized),
        seen: &mut FxSet<Name>,
        dec: &mut Decoder,
    ) -> Result<(), String> {
        if !seen.insert(m.clone()) {
            return Ok(());
        }
        let own = dirs.of(m);
        let olean = find_module_file(own, m, "olean");
        let ir = find_module_file(own, m, "ir");
        // The `.olean` is opened for its attributes when they are first asked for; it is the IR
        // too for a file outside the module system (no `.ir`). A module no file holds may be
        // a pack's (spec 017 FR54): its IR and attributes read from the pack's rows.
        let packs = &mut self.packs;
        let mut open = |p: &Path| -> Option<Arc<PackSrc>> {
            if let Some(src) = packs.get(p) {
                return Some(src.clone());
            }
            let src = PackSrc::open(p).ok()?;
            packs.insert(p.to_path_buf(), src.clone());
            Some(src)
        };
        if olean.is_none()
            && ir.is_none()
            && let Some((src, row)) = held_by_pack(own, m, &mut open)
        {
            let img = Src::Pack(src.clone(), row);
            let imports = img.with_md(|md| md.imports_with_meta(dec))?;
            for (i, _) in imports {
                self.load_module(&i, dirs, seen, dec)?;
            }
            return self.add_module(m.clone(), img, Olean::Pack(src, row), dec);
        }
        let (img, olean) = if let Some(ir) = ir {
            let olean = match olean {
                Some(p) => Olean::Path(p),
                None => Olean::Missing,
            };
            (open_ir_shared(&ir, &mut self.files)?, olean)
        } else if let Some(p) = &olean {
            let img = shared_image(std::slice::from_ref(p), &mut self.files, || {
                Image::open_chain(&[p]).map_err(err(p))
            })?;
            (img, Olean::Path(p.clone()))
        } else {
            return Err(format!("module {m} not found in {own:?}"));
        };
        let md = ModuleData::read(&img, img.root()).map_err(|e| format!("{m}: {e}"))?;
        for i in Self::imports(&img, &md, dec)? {
            self.load_module(&i, dirs, seen, dec)?;
        }
        self.add_module(m.clone(), Src::Image(img), olean, dec)
    }

    fn add_module(
        &mut self,
        m: Name,
        img: Src,
        olean: Olean,
        dec: &mut Decoder,
    ) -> Result<(), String> {
        let idx = self.mods.len();
        let (decls, hashes, inits, package, imports, is_module) = img
            .with_md(|md| {
                let decls = md.entries("Lean.IR.declMapExt")?;
                let mut hashes = Vec::with_capacity(decls.len());
                for &at in &decls {
                    let h = md.obj(at, |o| -> Result<u64, String> {
                        name_obj_hash(o.field(0).map_err(|e| e.to_string())?)
                    })??;
                    hashes.push(h);
                }
                let inits = md.name_pairs("Lean.regularInitAttr", dec)?;
                let mut package = None;
                if let Some(&at) = md.entries("Lean.modPkgExt")?.first() {
                    package = md.obj(at, |o| -> Result<Option<String>, String> {
                        if o.is_scalar() {
                            return Ok(None);
                        }
                        o.field(0)
                            .and_then(|s| s.string())
                            .map(Some)
                            .map_err(|e| e.to_string())
                    })??;
                }
                let imports = md.imports_with_meta(dec)?;
                Ok((decls, hashes, inits, package, imports, md.is_module()))
            })
            .map_err(|e| format!("{m}: {e}"))?;
        self.by_hash.reserve(decls.len());
        for (k, h) in hashes.into_iter().enumerate() {
            self.by_hash.push((h, idx as u32, k as u32));
        }
        for (d, i) in &inits {
            self.init.insert(d.clone(), i.clone());
        }
        self.module_order.push((m.clone(), inits.clone()));
        self.mods.push(Module {
            name: m,
            img,
            olean,
            package,
            is_module_ir: is_module,
            imports,
            inits,
            decls,
            attrs: OnceLock::new(),
            kernel: OnceLock::new(),
        });
        Ok(())
    }

    /// The module and `Decl` object of the declaration `f`, found by its name's hash: the last
    /// module loaded that declares it.
    fn find(&self, f: &Name) -> Option<(usize, At)> {
        match self.library {
            None => self.declared(f).last(),
            Some(_) => self.find_linked(f),
        }
    }

    /// The declarations named `f` that modules hold: the module and the `Decl` object of each, in the
    /// modules' order.
    fn declared<'a>(&'a self, f: &'a Name) -> impl Iterator<Item = (usize, At)> + 'a {
        let h = f.lean_hash();
        let start = self.by_hash.partition_point(|e| e.0 < h);
        let named = self.by_hash[start..].iter().take_while(move |e| e.0 == h);
        named.filter_map(move |&(_, m, k)| {
            let md = &self.mods[m as usize];
            let p = md.decls[k as usize];
            let is = |o: AnyObj<'_>| o.field(0).is_ok_and(|n| name_obj_is(n, f));
            md.img.with(p, is).ok()?.then_some((m as usize, p))
        })
    }

    /// The module declaring `f`, if `f` is known.
    fn module_of(&self, f: &Name) -> Option<&Module> {
        self.find(f).map(|(m, _)| &self.mods[m])
    }

    /// The attributes of the module declaring `f` (an interpreter error when its `.olean` cannot
    /// be read).
    fn attrs_of(&self, f: &Name) -> Option<&Attrs> {
        let m = self.module_of(f)?;
        let attrs = match &m.olean {
            Olean::Pack(src, linked::WHOLE) => self.core_attrs(src, f),
            _ => m.attrs(),
        };
        Some(attrs.unwrap_or_else(|e| crate::interp::throw(e)))
    }

    /// The modules, in import order (dependencies first), with what compiling their
    /// initialization functions needs.
    pub fn module_infos(&self) -> Result<Vec<ModuleInfo>, String> {
        let by_name = self.module_index();
        let uses_lean = self.uses_lean(&by_name);
        let mut dec = Decoder::new();
        let mut names: Vec<Vec<Name>> = Vec::with_capacity(self.mods.len());
        for m in &self.mods {
            names.push(m.decl_names(&mut dec)?);
        }
        // A name declared by two modules is the last one's, as [`FileEnv::find`] finds it.
        let mut owner: FxMap<&Name, usize> = FxMap::default();
        for (i, ns) in names.iter().enumerate() {
            for n in ns {
                owner.insert(n, i);
            }
        }
        let owned: Vec<Vec<Name>> = names
            .iter()
            .enumerate()
            .map(|(i, ns)| sorted_decls(ns.iter().filter(|n| owner[n] == i).cloned().collect()))
            .collect();
        drop(owner);
        owned
            .into_iter()
            .enumerate()
            .map(|(i, ds)| self.module_info(i, &by_name, &uses_lean, ds))
            .collect()
    }

    /// Each module's name, package and imports (with their `meta` flag), in import order: what
    /// opening the environment read, no declaration decoded and no `.olean` opened.
    pub fn module_headers(&self) -> impl Iterator<Item = (&Name, Option<&str>, &[(Name, bool)])> {
        self.mods
            .iter()
            .map(|m| (&m.name, m.package.as_deref(), m.imports.as_slice()))
    }

    /// The infos of the modules `names` (other names are left out), in import order, as
    /// [`FileEnv::module_infos`] gives them, but with every declaration listed only for a module
    /// `whole` accepts (asked of its info before any is listed); another lists only its
    /// `@[export]` declarations, whose C names other code may call. Only these modules'
    /// attributes are read, and only their declarations' names decoded (spec 035 FR10: an
    /// executable's shim needs a few modules out of `Lean`'s thousands, whose 180,000 names
    /// [`FileEnv::module_infos`] decodes).
    pub fn module_infos_of(
        &self,
        names: &FxSet<Name>,
        whole: &dyn Fn(&ModuleInfo) -> bool,
    ) -> Result<Vec<ModuleInfo>, String> {
        let by_name = self.module_index();
        let uses_lean = self.uses_lean(&by_name);
        let mut dec = Decoder::new();
        let mut out = Vec::new();
        for (i, m) in self.mods.iter().enumerate() {
            if !names.contains(&m.name) {
                continue;
            }
            let mut info = self.module_info(i, &by_name, &uses_lean, Vec::new())?;
            let all = whole(&info);
            let exports = &m.attrs()?.exports;
            let ds: Vec<Name> = m
                .decl_names(&mut dec)?
                .into_iter()
                .filter(|n| all || exports.contains_key(n))
                // A name declared by two modules is the last one's, as `find` finds it.
                .filter(|n| self.find(n).is_some_and(|(j, _)| j == i))
                .collect();
            info.decls = sorted_decls(ds);
            out.push(info);
        }
        Ok(out)
    }

    /// Each module's index, by name.
    fn module_index(&self) -> FxMap<&Name, usize> {
        self.mods
            .iter()
            .enumerate()
            .map(|(i, m)| (&m.name, i))
            .collect()
    }

    /// `usesModuleFrom env Lean` of each module: a module of package `Lean` in its import closure.
    fn uses_lean(&self, by_name: &FxMap<&Name, usize>) -> Vec<bool> {
        let lean = Name::from_dotted("Lean");
        let mut uses_lean = vec![false; self.mods.len()];
        for (i, m) in self.mods.iter().enumerate() {
            uses_lean[i] = m.imports.iter().any(|(n, _)| {
                lean.is_prefix_of(n) || by_name.get(n).is_some_and(|&j| uses_lean[j])
            });
        }
        uses_lean
    }

    /// Module `i`'s info, its declarations `decls`.
    fn module_info(
        &self,
        i: usize,
        by_name: &FxMap<&Name, usize>,
        uses_lean: &[bool],
        decls: Vec<Name>,
    ) -> Result<ModuleInfo, String> {
        let m = &self.mods[i];
        let attrs = m.attrs()?;
        Ok(ModuleInfo {
            name: m.name.clone(),
            package: m.package.clone(),
            is_module: attrs.is_module.unwrap_or(m.is_module_ir),
            imports: m
                .imports
                .iter()
                .map(|(n, meta)| {
                    let pkg = by_name.get(n).and_then(|&j| self.mods[j].package.clone());
                    (n.clone(), *meta, pkg)
                })
                .collect(),
            decls,
            inits: linked::inits(&attrs.builtin_inits, &m.inits),
            meta: attrs.meta.clone(),
            uses_lean: uses_lean[i],
        })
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
        self.module_of(f).and_then(|m| m.package.as_deref())
    }

    /// The number of declarations, over all modules.
    pub fn num_decls(&self) -> usize {
        self.by_hash.len()
    }

    /// The names of the declarations, each once and decoded (every module's: a scan of the whole
    /// environment, which a lookup by name does not need).
    pub fn decl_names(&self) -> Result<Vec<Name>, String> {
        let mut dec = Decoder::new();
        let mut out = Vec::with_capacity(self.by_hash.len());
        for m in &self.mods {
            for &p in &m.decls {
                out.push(
                    m.img
                        .with(p, |o| o.field(0).and_then(|n| dec.name(n)))?
                        .map_err(|e| format!("{}: {e}", m.name))?,
                );
            }
        }
        let mut seen = crate::code::FxSet::with_capacity_and_hasher(out.len(), Default::default());
        out.retain(|n| seen.insert(n.clone()));
        Ok(out)
    }

    /// The IR declaration of `f`.
    pub fn decl(&self, f: &Name) -> Option<Result<Decl, String>> {
        self.find(f).map(|(m, p)| self.decl_at(m, p, f))
    }

    /// The declarations of the main module, sorted by name.
    pub fn main_module_decls(&self) -> Result<Vec<Name>, String> {
        let Some(main) = self.mods.last() else {
            return Ok(Vec::new());
        };
        let mut dec = Decoder::new();
        let mut v = main
            .decls
            .iter()
            .map(|&p| {
                main.img
                    .with(p, |o| o.field(0).and_then(|n| dec.name(n)))?
                    .map_err(|e| format!("{}: {e}", main.name))
            })
            .collect::<Result<Vec<Name>, String>>()?;
        v.sort_by_cached_key(|n| n.to_string());
        // A name the module declares twice (`IR.addDecl` replacing a declaration's IR) once.
        v.dedup();
        Ok(v)
    }
}

impl crate::jit::JitEnv for FileEnv {
    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.decoded.read().unwrap().get(f) {
            return d.clone();
        }
        let d = match FileEnv::decl(self, f) {
            _ if self.library.is_some() => self.compilers_decl(f, true),
            None => None,
            Some(Ok(d)) => Some(Arc::new(d)),
            Some(Err(e)) => crate::interp::throw(e),
        };
        self.decoded.write().unwrap().insert(f.clone(), d.clone());
        d
    }

    fn signature(&self, f: &Name) -> Option<crate::types::Signature> {
        let d = match self.library {
            Some(_) => self.compilers_decl(f, false),
            None => self.body(f),
        };
        d.map(crate::types::Signature::new)
    }

    fn id(&self, f: &Name) -> FnId {
        match self.is_cores(f) {
            true => intern_in(Scope::Library, &linked::plain(f)),
            false => intern(f),
        }
    }

    fn native(&self, f: &Name, sym: &str) -> *mut std::ffi::c_void {
        // spec 015 FR77: a library's own function has no native code here, whatever has its symbol.
        use crate::types::Callable as _;
        let own = self.library.is_some() && !self.is_native(f);
        if own && self.signature(f).is_some_and(|d| d.ext().is_none()) {
            return std::ptr::null_mut();
        }
        abi::lookup_native(sym)
    }

    fn compiles(&self, d: &Decl) -> bool {
        let Decl::Fdecl { name, body, .. } = d else {
            return true;
        };
        if !self.is_cores(name) {
            return true;
        }
        let mut used = Vec::new();
        body.callees(&mut used);
        used.iter().all(|f| self.is_cores(f))
    }

    fn places(&self, m: &Name) -> Result<Places, String> {
        let module = self.mods.iter().find(|x| x.name == *m);
        module.map_or_else(|| Ok(Places::default()), Module::starts)
    }

    fn facts(&self, f: &Name) -> Option<Arc<DeclFacts>> {
        if let Some(x) = self.facts.read().unwrap().get(f) {
            return x.clone();
        }
        let x = self.find(f).and_then(|(m, p)| {
            let arity = self.mods[m]
                .img
                .with(p, |o| Decoder::new().decl(o, Some(f.clone())))
                .ok()?
                .ok()?
                .params()
                .len();
            // An `.olean` that cannot be read gives no facts: they only ever speed code up.
            self.mods[m]
                .kernel_facts(&linked::plain(f), arity)
                .ok()
                .flatten()
                .map(Arc::new)
        });
        self.facts.write().unwrap().insert(f.clone(), x.clone());
        x
    }
}

impl Env for FileEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if let Some(c) = self.codes.read().unwrap().get(&f) {
            return c.clone();
        }
        let name = name_of(f);
        let code = match &self.library {
            Some(library) => self.linked_code(library.number, f),
            None => self.find(&name).map(|(m, p)| {
                let d = self.decl_at(m, p, &name).and_then(|d| compile(&d));
                Arc::new(d.unwrap_or_else(|e| crate::interp::throw(e)))
            }),
        };
        // (the first of two threads that decoded it: a declaration has one code)
        let mut codes = self.codes.write().unwrap();
        codes.entry(f).or_insert(code).clone()
    }

    fn library(&self) -> u32 {
        self.library.as_ref().map_or(0, |l| l.number)
    }

    fn gives(&self, scope: Scope, f: &Name) -> bool {
        (scope == Scope::Library) == self.is_cores(f)
    }

    fn module_has_native_code(&self, f: &Name) -> bool {
        self.library.is_none() || self.is_native(f)
    }

    fn symbol_stem(&self, f: &Name) -> String {
        linked::plain(f).mangle(&package_symbol_prefix(self.package_of(f)))
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        self.attrs_of(f)?.exports.get(&linked::plain(f)).cloned()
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
        self.module_of(f)
            .is_some_and(|m| crate::interp::stock_library_module(&m.name))
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        // `getInitFnNameFor?`: `[builtin_init]` or `[init]` with an initializer (not `IO Unit`).
        if self.library.is_some() {
            return self.initializes(f);
        }
        let with_fn = |i: Option<&Name>| i.is_some_and(|i| !i.is_anonymous());
        with_fn(self.init.get(f)) || with_fn(self.attrs_of(f).and_then(|a| a.builtin_init.get(f)))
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
        if let Some(library) = &self.library {
            let (a, b) = crate::interp::library_ctx(library.number);
            return (a as usize, b as usize);
        }
        let i = *self.reg.get().expect("FileEnv used before into_env");
        (abi::lean_box(i) as usize, abi::lean_box(0) as usize)
    }

    fn closure_ctx(&self) -> (Obj, Obj) {
        let (a, b) = self.identity();
        (a as Obj, b as Obj)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 047 FR1: a declaration's facts come from its constant's kernel type in its module's
    /// `.olean` (`Fin.add (n : Nat) (a b : Fin n) : Fin n`: its result below its first argument),
    /// and a pack holding the module gives the same facts.
    #[test]
    fn kernel_types_give_facts_from_oleans_and_packs() {
        use crate::facts::ValFact;
        use crate::jit::JitEnv as _;
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let olean = lib
            .join("Init")
            .join("Data")
            .join("Fin")
            .join("Basic.olean");
        if !olean.is_file() {
            return;
        }
        let m = Name::from_dotted("Init.Data.Fin.Basic");
        let env =
            FileEnv::open_modules(std::slice::from_ref(&m), std::slice::from_ref(&lib)).unwrap();
        let add = Name::from_dotted("Fin.add");
        let facts = env.facts(&add).expect("Fin.add's facts");
        assert_eq!(
            facts.params,
            vec![ValFact::Any, ValFact::BelowParam(0), ValFact::BelowParam(0)]
        );
        assert_eq!(facts.ret, ValFact::BelowParam(0));
        assert!(env.facts(&Name::from_dotted("Fin.toNat")).is_some());

        let d = std::env::temp_dir().join(format!("slean-pack-facts-{}", std::process::id()));
        std::fs::create_dir_all(&d).unwrap();
        let img = Image::open_chain(&[&olean]).unwrap();
        let bytes =
            slean_pack::adapter::module_pack("Init.Data.Fin.Basic", &img, None, vec![]).unwrap();
        let path = d.join("Basic.slean");
        std::fs::write(&path, bytes).unwrap();
        let src = PackSrc::open(&path).unwrap();
        assert_eq!(
            src.kernel_facts(&add, 3, Some(0)).unwrap(),
            Some((*facts).clone())
        );
        // Every declaration of the module: the same facts from the pack, instance binders
        // included.
        let mut insts = 0;
        for n in env.module_infos().unwrap().last().unwrap().decls.iter() {
            let Some(d) = crate::jit::JitEnv::body(&env, n) else {
                continue;
            };
            let from_olean = env.facts(n).map(|f| (*f).clone());
            let from_pack = src.kernel_facts(n, d.params().len(), None).unwrap();
            assert_eq!(from_olean, from_pack, "{n}");
            insts += from_pack.map_or(0, |f| f.insts.iter().filter(|i| **i).count());
        }
        assert!(insts > 0, "some declaration takes an instance");
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR64: a module whose directory the caller knows is read there and nowhere else, whatever
    /// else the other directories have under its name: two packages' `Main`, and one that is gone.
    #[test]
    fn a_module_is_read_from_its_own_directory() {
        struct Dirs(PathBuf, Vec<PathBuf>);
        impl ModuleDirs for Dirs {
            fn of(&self, m: &Name) -> &[PathBuf] {
                if m.to_string() == "Main" {
                    std::slice::from_ref(&self.0)
                } else {
                    &self.1
                }
            }
        }
        let Ok(sysroot) = crate::abi::toolchain_dir() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-ir-own-dir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        // The first package's `Main` holds what `Init.Coe` does, the second's what
        // `Init.Data.Fin.Basic` does; the third has none.
        for (package, olean) in [
            ("a", Some("Coe.olean")),
            ("b", Some("Data/Fin/Basic.olean")),
            ("c", None),
        ] {
            std::fs::create_dir_all(d.join(package)).unwrap();
            if let Some(olean) = olean {
                let img = Image::open_chain(&[&lib.join("Init").join(olean)]).unwrap();
                let pack = slean_pack::adapter::module_pack("Main", &img, None, vec![]).unwrap();
                std::fs::write(d.join(package).join("Main.slean"), pack).unwrap();
            }
        }
        let main = Name::from_dotted("Main");
        let search = vec![d.join("a"), d.join("b"), lib.clone()];
        let opened = |package: &str| {
            let dirs = Dirs(d.join(package), search.clone());
            FileEnv::open_modules(std::slice::from_ref(&main), &dirs)
        };
        let adds =
            |env: FileEnv| crate::jit::JitEnv::body(&env, &Name::from_dotted("Fin.add")).is_some();
        assert!(!adds(opened("a").unwrap()));
        assert!(adds(opened("b").unwrap()));
        assert!(opened("c").is_err());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR54, DEC-12: a module is its own pack, its last build's, though its package's pack
    /// holds it too: past 64 modules a package's build puts them in one pack, and the next build of
    /// an edited module writes one of its own beside it. (The package's was read first: programs and
    /// ahead-of-time libraries kept the code from before the edit, Dec 21.)
    #[test]
    fn a_module_built_since_its_package_s_pack_is_its_own() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-ir-own-pack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        // Two versions of `P.M`: what `Init.Coe` holds, then what `Init.Data.Fin.Basic` does.
        let version = |olean: &str| {
            let img = Image::open_chain(&[&lib.join("Init").join(olean)]).unwrap();
            slean_pack::adapter::module_pack("P.M", &img, None, vec![]).unwrap()
        };
        let first = slean_pack::raw::Pack::open(Arc::new(version("Coe.olean"))).unwrap();
        let none = slean_pack::lake_traces::Records::new();
        slean_pack::local_pack::compact_package(&d, "P", &[&first], &none).unwrap();
        let m = Name::from_dotted("P.M");
        let holds_the_second = || {
            let search = [d.clone(), lib.clone()];
            let env = FileEnv::open_modules(std::slice::from_ref(&m), &search).unwrap();
            crate::jit::JitEnv::body(&env, &Name::from_dotted("Fin.add")).is_some()
        };
        assert!(!holds_the_second());
        std::fs::create_dir_all(d.join("P")).unwrap();
        std::fs::write(d.join("P/M.slean"), version("Data/Fin/Basic.olean")).unwrap();
        assert!(holds_the_second());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 035 FR10: environments of one process open at the same time share a module's image
    /// (one mapping, not one per executable's shim), and a module whose file changed is opened
    /// again.
    #[test]
    fn open_environments_share_their_modules_images() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-shared-image-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("Init")).unwrap();
        for f in ["Prelude.ir", "Prelude.ir.sig", "Prelude.olean"] {
            std::fs::copy(lib.join("Init").join(f), d.join("Init").join(f)).unwrap();
        }
        let prelude = Name::from_dotted("Init.Prelude");
        let search = vec![d.clone()];
        let a = FileEnv::open_modules(std::slice::from_ref(&prelude), &search).unwrap();
        let b = FileEnv::open_modules(std::slice::from_ref(&prelude), &search).unwrap();
        assert!(Arc::ptr_eq(a.mods[0].image(), b.mods[0].image()));
        // The file rewritten (a rebuilt module): its new contents are opened.
        let ir = d.join("Init").join("Prelude.ir");
        let bytes = std::fs::read(&ir).unwrap();
        std::fs::remove_file(&ir).unwrap();
        std::fs::write(&ir, bytes).unwrap();
        let c = FileEnv::open_modules(std::slice::from_ref(&prelude), &search).unwrap();
        assert!(!Arc::ptr_eq(a.mods[0].image(), c.mods[0].image()));
        assert_eq!(a.num_decls(), c.num_decls());
        // Kept only while an environment holds it.
        let weak = Arc::downgrade(c.mods[0].image());
        drop((a, b, c));
        assert!(weak.upgrade().is_none());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 015 FR71: an environment tells that a module it read was built again since: its IR, or
    /// the `.olean` it read the attributes from later, or the pack holding it, by the pack's
    /// contents (Lake fills its records into a pack in place). The library's update took a module
    /// it had read, built again while it ran, for current: old code under the new IR's hash.
    #[test]
    fn a_module_built_again_since_it_was_read_is_noticed() {
        let Ok(sysroot) = crate::abi::toolchain_dir() else {
            return;
        };
        let init = sysroot.join("lib").join("lean").join("Init");
        if !init.join("Prelude.ir").is_file() {
            return;
        }
        let d = std::env::temp_dir().join(format!("slean-rebuilt-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        let (files, pack) = (d.join("files"), d.join("pack"));
        for dir in [&files, &pack] {
            std::fs::create_dir_all(dir.join("Init")).unwrap();
        }
        for f in ["Prelude.ir", "Prelude.ir.sig", "Prelude.olean"] {
            std::fs::copy(init.join(f), files.join("Init").join(f)).unwrap();
        }
        let prelude = Name::from_dotted("Init.Prelude");
        let open = |dir: &PathBuf| {
            FileEnv::open_modules(std::slice::from_ref(&prelude), std::slice::from_ref(dir))
                .unwrap()
        };
        // Built again: another file in its place.
        let replace = |f: &Path, bytes: &[u8]| {
            let new = f.with_extension("new");
            std::fs::write(&new, bytes).unwrap();
            std::fs::rename(&new, f).unwrap();
        };
        let (ir, olean) = (
            files.join("Init").join("Prelude.ir"),
            files.join("Init").join("Prelude.olean"),
        );
        let env = open(&files);
        assert_eq!(env.rebuilt(), None);
        replace(&olean, &std::fs::read(&olean).unwrap());
        assert_eq!(env.rebuilt(), None, "an `.olean` it has not read");
        env.module_infos().unwrap();
        assert_eq!(env.rebuilt(), None);
        replace(&olean, &std::fs::read(&olean).unwrap());
        assert_eq!(env.rebuilt(), Some(olean.as_path()));
        let env = open(&files);
        replace(&ir, &std::fs::read(&ir).unwrap());
        assert_eq!(env.rebuilt(), Some(ir.as_path()));

        let packed = |module: &str| {
            let olean = init.join(format!("{module}.olean"));
            let parts = Image::open_chain(&[&olean]).unwrap();
            slean_pack::adapter::module_pack("Init.Prelude", &parts, None, vec![]).unwrap()
        };
        let held = pack.join("Init").join("Prelude.slean");
        std::fs::write(&held, packed("Prelude")).unwrap();
        let env = open(&pack);
        assert_eq!(env.rebuilt(), None);
        replace(&held, &packed("Prelude"));
        assert_eq!(env.rebuilt(), None, "the same contents");
        replace(&held, &packed("Core"));
        assert_eq!(env.rebuilt(), Some(held.as_path()));
        let _ = std::fs::remove_dir_all(&d);
    }
}
