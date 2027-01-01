//! An interpreter environment read from module files: the IR of a module and of everything it
//! imports, indexed by declaration name and decoded and compiled on first use.
//!
//! Besides the IR (`.ir` for module-system modules, else the `.olean`), each module's `.olean`
//! provides the `[builtin_init]` and `[export]` attributes the interpreter consults, read once a
//! declaration of the module is asked about.

mod linked;

use crate::code::FxSet;
pub(crate) use linked::Linked;
use slean_base::code_exts::CodeExt;
use slean_base::desks;
use slean_base::modname;
use slean_base::name;
use slean_base::names;
use slean_base::part::Part;
use slean_base::sync::{Arc, OnceLock, RwLock};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use slean_olean::{Image, ModuleData, Ptr};

use crate::abi::{self, Obj};
use crate::code::{Code, FnId, FxMap, Listed, compile, intern, name_of};
use crate::decode::{Decoder, View};
use crate::init_order::{Init, Places, entry_place};
use crate::interp::{Env, register_env, type_returns_uint32};
use crate::load::FileObj;
use crate::meant::Named;
use crate::name::Name;
use crate::packobj::{PackObj, PackSrc};
use crate::types::{Constructor, Decl};
use slean_pack::format::Ref;
use slean_pack::held::{self, Found, Now, directory, module_in};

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

mod modules;
pub use modules::Modules;
use modules::{Declared, Got, GotModule, Kept, Number, Time};

/// Where a module is.
struct Place {
    dir: PathBuf,
    /// Its `.ir`, where its code is when it has one.
    ir: Option<PathBuf>,
    /// Its data, with its code when it has no `.ir`. (In a pack beside an `.ir` when `leanir` wrote that:
    /// `compiler.postponeCompile`, spec 017 FR46.)
    data: Option<Found>,
}

/// Where the module `m` is of those in `dirs`, as an import finds it (`slean_pack::held`).
fn find(dirs: &[PathBuf], m: &Name) -> Result<Option<Place>, String> {
    let e = |e: slean_pack::held::Unread| e.to_string();
    let root = m.parts().next().unwrap_or(names::Part::Str(""));
    match directory(&Now, dirs, root).map_err(e)? {
        Some(dir) => Place::in_dir(&Now, dir, m),
        None => Ok(None),
    }
}

impl Place {
    /// Where the module `m` is in the directory `dir`, if it's there.
    fn in_dir(view: &impl held::View, dir: &Path, m: &Name) -> Result<Option<Place>, String> {
        let ir = Some(modname::path(dir, m, Part::Ir));
        let ir = ir.filter(|p| view.exists(p) && !view.is_dir(p) && p.is_file());
        let data = module_in(view, dir, m).map_err(|e| e.to_string())?;
        let dir = dir.to_path_buf();
        let there = ir.is_some() || data.is_some();
        Ok(there.then_some(Place { dir, ir, data }))
    }

    /// The module's code and its data, for its attributes, a pack opened by `open`.
    fn read(
        &self,
        open: &mut dyn FnMut(&Path) -> Result<Arc<PackSrc>, String>,
    ) -> Result<(Src, Olean), String> {
        let data = match &self.data {
            Some(Found::Files(olean)) => Olean::Path(olean.clone()),
            Some(Found::Held(held)) => Olean::Pack(open(held.path())?, held.row()),
            Some(Found::Other(own)) => return Err(slean_pack::held::made_by_another(own)),
            None => Olean::Missing,
        };
        let code = match (&self.ir, &data) {
            (Some(ir), _) => open_ir(ir)?,
            (None, Olean::Pack(src, row)) => Src::Pack(src.clone(), *row),
            (None, Olean::Path(p)) => open_olean(p)?,
            (None, _) => return Err("a module without code".into()),
        };
        Ok((code, data))
    }
}

/// What tells the code of the module `m` on `search_path` from any other: the hashes of the files it's in, or in which pack
/// it is and where (`pk`, then what `slean_pack::held::identity` says).
pub(crate) fn code_identity(m: &Name, search_path: &[PathBuf]) -> Result<String, String> {
    let hash = |p: &Path| {
        let bytes = std::fs::read(p).map_err(err(p))?;
        Ok::<_, String>(slean_base::hash::hex(&slean_base::hash::digest(&bytes)))
    };
    match find(search_path, m)? {
        Some(Place { ir: Some(ir), .. }) => {
            // (its signatures are a file of their own, read too)
            let sig = Some(Part::IrSig.beside(&ir)).filter(|p| p.is_file());
            let sig = sig.map(|p| hash(&p)).transpose()?.unwrap_or_default();
            Ok(format!("{} {sig}", hash(&ir)?))
        }
        Some(Place {
            data: Some(Found::Files(olean)),
            ..
        }) => hash(&olean),
        Some(Place {
            data: Some(Found::Held(held)),
            ..
        }) => Ok(format!("pk{}", slean_pack::held::identity(&held)?)),
        _ => Err(format!("{m}: no IR on {search_path:?}")),
    }
}

/// spec 015 FR78: a module that an environment imports, or that one of its modules imports, as its files say.
pub struct OnDisk {
    name: Name,
    /// Its files, each with which pack it is, if it's one.
    files: Vec<(PathBuf, Option<slean_pack::raw::Key>)>,
    /// Its IR, and its data.
    img: Src,
    olean: Olean,
}

impl OnDisk {
    /// The module `m` in `dirs`, as every reader finds it.
    pub fn find(m: &Name, dirs: &[PathBuf]) -> Result<OnDisk, String> {
        let place = find(dirs, m)?.ok_or_else(|| format!("module {m} not found in {dirs:?}"))?;
        OnDisk::at(m, &place)
    }

    /// The module `m`, of which an import read `file`: as every reader finds it in the directory where it has that file. (Lake's
    /// artifact cache has no such directory: there each file is alone.)
    pub fn beside(m: &Name, file: &Path) -> Result<OnDisk, String> {
        let own = modname::dir_of(file, m);
        // (a pack of several modules is in the directory itself)
        for dir in [own, file.parent()].into_iter().flatten() {
            let Some(place) = Place::in_dir(&Now, dir, m)? else {
                continue;
            };
            let of = OnDisk::at(m, &place)?;
            if of.files.iter().any(|(its, _)| its == file) {
                return Ok(of);
            }
        }
        Err(format!("{}: no file of {m} where it is", file.display()))
    }

    fn at(m: &Name, place: &Place) -> Result<OnDisk, String> {
        let (img, olean) = place.read(&mut |p| PackSrc::open(p))?;
        let mut files = Vec::new();
        match (&place.ir, &img) {
            (Some(ir), Src::Pack(src, _)) => files.push((ir.clone(), Some(src.pack_key()))),
            (Some(ir), _) => files.extend([(Part::IrSig.beside(ir), None), (ir.clone(), None)]),
            (None, _) => {}
        }
        let pack = match &olean {
            Olean::Pack(src, _) => Some(src.pack_key()),
            _ => None,
        };
        match &place.data {
            Some(Found::Files(olean)) => {
                let parts = [Part::Olean, Part::Server, Part::Private];
                files.extend(parts.map(|part| (part.beside(olean), None)));
            }
            Some(Found::Held(held)) => files.push((held.path().to_path_buf(), pack)),
            // (it wasn't read: [`Place::read`])
            Some(Found::Other(_)) | None => {}
        }
        let name = m.clone();
        Ok(OnDisk {
            name,
            files,
            img,
            olean,
        })
    }

    /// Its files, each with which pack it is, if it's one.
    pub fn files(&self) -> impl Iterator<Item = (&Path, Option<slean_pack::raw::Key>)> {
        self.files
            .iter()
            .map(|(file, pack)| (file.as_path(), *pack))
    }

    /// Which pack holds its data, if one does.
    pub fn pack(&self) -> Option<slean_pack::raw::Key> {
        match &self.olean {
            Olean::Pack(src, _) => Some(src.pack_key()),
            _ => None,
        }
    }

    /// Whether it's of the module system, and its imports, each with its flags `importAll`, `isExported` and `isMeta`.
    pub fn imports(&self) -> Result<(bool, Vec<(Name, [bool; 3])>), String> {
        let read = |md: Md<'_>| Ok((md.is_module(), md.imports(&mut Decoder::new())?));
        self.img.with_md(read)
    }

    /// Whether it initializes something when it's loaded as native code, but for what its imports do.
    pub fn initializes(&self) -> Result<bool, String> {
        let any = |md: &Md<'_>, ext| {
            Ok::<_, String>(!md.name_pairs(ext, &mut Decoder::new())?.is_empty())
        };
        let of_data = |md: &Md<'_>| Ok(any(md, CodeExt::BuiltinInit)? || any(md, CodeExt::Init)?);
        Ok(self.olean.with(&self.name, true, of_data)?.unwrap_or(false))
    }

    /// spec 015 FR78: the functions that it names where Lean's compiler takes names from it into other modules' code.
    pub fn named(&self) -> Result<Named, String> {
        named(&self.name, &self.img, &self.olean)
    }
}

/// spec 015 FR78: the functions that the module `m`, of the IR `img` and the data `olean`, names where Lean's compiler takes
/// names from it into other modules' code: in its `.olean`, and in its `.ir.sig`, where its bodies are when `leanir` compiled
/// it; its `.ir` has those that stay in the module too, then.
fn named(m: &Name, img: &Src, olean: &Olean) -> Result<Named, String> {
    let data = olean.with(m, false, named_in)?;
    let mut data = data.ok_or_else(|| "no data".to_string())?;
    data.extend(img.with_sig(named_in)?.unwrap_or_default());
    let ir = img.with_md(|md| match md.is_module() {
        true if !img.is_ir() => Err("a module of the module system without its `.ir`".into()),
        true => named_in(&md),
        false => Ok(FxSet::default()),
    })?;
    let any = false;
    Ok(Named { data, ir, any })
}

struct Module {
    name: Name,
    /// The directory that it was found in.
    dir: Option<PathBuf>,
    /// Its IR (or `.olean`) image, shared by every environment of the process that loads the same
    /// file ([`shared_image`]), or the pack holding it (spec 017 FR54).
    img: Src,
    /// Its `.olean`, for the attributes its IR file does not hold ([`Module::attrs`]).
    olean: Olean,
    package: Option<String>,
    /// A module-system file (`module` header), as the IR's module data says (the `.olean`'s, read
    /// with the attributes, is the one [`FileEnv::module_infos`] reports).
    is_module_ir: bool,
    /// Imports, each with its flags `importAll`, `isExported` and `isMeta`.
    imports: Vec<(Name, [bool; 3])>,
    /// `[init]` pairs, in attribute order (anonymous initializer: an `IO Unit` initialization
    /// function).
    inits: Vec<(Name, Name)>,
    /// `Lean.IR.declMapExt`'s entries (`Decl` objects), sorted by `Name.quickLt` of their names as
    /// Lean writes them.
    decls: Vec<At>,
    /// The attributes its `.olean` holds, read once a declaration of the module is asked about.
    attrs: OnceLock<Result<Attrs, String>>,
    /// Those of its constants that have a name such as the compiler gives ([`Module::declares`]), read once somebody asks.
    named_as_made: OnceLock<Result<FxSet<Name>, String>>,
}

/// Where a module's `.olean` is.
enum Olean {
    /// The module has none (its IR file's module data stands in).
    Missing,
    /// Not opened until the attributes are read.
    Path(PathBuf),
    /// All its parts, each wherever it is, not opened until they are read.
    Parts(Vec<PathBuf>),
    Open(Image),
    /// Module `row` of a pack: its first data part (spec 017 FR54).
    Pack(Arc<PackSrc>, u32),
}

/// The row that stands for all the modules of a pack (`Linked::add_core`).
const WHOLE: u32 = u32::MAX;

impl Olean {
    /// `k` of the module data of the module's `.olean`: of its first part, or with `whole` of its
    /// last, which holds what a module of the module system does not export too. `None` without an
    /// `.olean`.
    fn with<T>(
        &self,
        m: &Name,
        whole: bool,
        k: impl FnOnce(&Md<'_>) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        let opened;
        let o = match self {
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
            Olean::Parts(files) => {
                let n = if whole { files.len() } else { 1 };
                let files = &files[..n.min(files.len())];
                let what = files.first().map_or_else(PathBuf::new, PathBuf::clone);
                opened = Image::open_chain(files).map_err(err(&what))?;
                &opened
            }
            Olean::Pack(src, row) => {
                let part = if whole {
                    src.whole_part(*row)
                } else {
                    src.olean_part(*row)
                }
                .ok_or_else(|| format!("{m}: no data part"))?;
                let (tt, values) = src.views()?;
                let md = Md::Pack(
                    PackObj::new(src, tt, values, Ref::Value(part.entries)),
                    part,
                );
                return k(&md).map(Some);
            }
        };
        let omd = ModuleData::read(o, o.root()).map_err(|e| wrong_in(o, &e))?;
        k(&Md::File(o, &omd)).map(Some)
    }

    /// Where the module's declarations start in its source (`Lean.declRangeExt`). An error when some were
    /// compiled after the module (`compiler.postponeCompile`): each after what it calls, wherever that
    /// starts.
    fn starts(&self, m: &Name) -> Result<Places, String> {
        let mut dec = Decoder::new();
        let read = self.with(m, true, |md| {
            let later = md.entries(CodeExt::Later)?;
            if !later.is_empty() {
                return Err("its declarations were compiled in another order".to_string());
            }
            let entries = md.entries(CodeExt::Ranges)?.into_iter();
            let place = |at| md.read(at, |o| entry_place(o, &mut dec));
            entries.map(place).collect()
        })?;
        Ok(read.unwrap_or_default())
    }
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
    fn keeper<'k>(self) -> crate::decode::Keeper<'k>
    where
        Self: 'k,
    {
        match self {
            AnyObj::File(o) => o.keeper(),
            AnyObj::Pack(o) => o.keeper(),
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
    fn with_str<R>(self, f: impl FnOnce(&str) -> R) -> crate::decode::Result<R> {
        match self {
            AnyObj::File(o) => o.with_str(f),
            AnyObj::Pack(o) => o.with_str(f),
        }
    }
    fn with_last_part<R>(self, f: impl FnOnce(names::Part<'_>) -> R) -> crate::decode::Result<R> {
        match self {
            AnyObj::File(o) => o.with_last_part(f),
            AnyObj::Pack(o) => o.with_last_part(f),
        }
    }
    fn name_hash(self) -> crate::decode::Result<Option<u64>> {
        match self {
            AnyObj::File(o) => o.name_hash(),
            AnyObj::Pack(o) => o.name_hash(),
        }
    }
    fn number(self) -> crate::decode::Result<(bool, Vec<u64>)> {
        match self {
            AnyObj::File(o) => o.number(),
            AnyObj::Pack(o) => o.number(),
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
    /// Whether this is the name `n`.
    fn is_name(self, n: &Name) -> crate::decode::Result<bool> {
        match self {
            AnyObj::Pack(PackObj {
                tt,
                r: Ref::Name(id),
                ..
            }) => tt
                .is_name(id, n)
                .map_err(|e| crate::decode::DecodeError(e.to_string())),
            o => name_obj_is(o, n),
        }
    }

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
                Ok(f(AnyObj::Pack(PackObj::new(src, tt, values, r))))
            }
            _ => Err("an object of another source".into()),
        }
    }

    /// What `read` reads of the object `at`; an error names the file (spec 017 FR74).
    fn read<R>(
        &self,
        at: At,
        read: impl FnOnce(AnyObj<'_>) -> crate::decode::Result<R>,
    ) -> Result<R, String> {
        self.with(at, read)?.map_err(|e| self.wrong(&e))
    }

    /// spec 017 FR74: what's said of what can't be read of it: which file it is, and what's wrong with it.
    fn wrong(&self, what: &dyn std::fmt::Display) -> String {
        match self {
            Src::Image(img) => wrong_in(img, what),
            Src::Pack(src, _) => src.wrong(what),
        }
    }

    /// `f` of this source's module data: its image's root, or its pack's IR part.
    fn with_md<R>(&self, f: impl FnOnce(Md<'_>) -> Result<R, String>) -> Result<R, String> {
        match self {
            Src::Image(img) => {
                let md = ModuleData::read(img, img.root()).map_err(|e| wrong_in(img, &e))?;
                f(Md::File(img, &md))
            }
            Src::Pack(src, row) => {
                let part = src
                    .ir_part(*row)
                    .ok_or_else(|| format!("{}: module {row} has no part", src.path.display()))?;
                let (tt, values) = src.views()?;
                f(Md::Pack(
                    PackObj::new(src, tt, values, Ref::Value(part.entries)),
                    part,
                ))
            }
        }
    }
}

impl Src {
    /// Whether it's what a module's `.ir` has, and not its data's.
    fn is_ir(&self) -> bool {
        match self {
            Src::Image(img) => img.parts().len() > 1,
            Src::Pack(src, row) => src.sig_part(*row).is_some(),
        }
    }

    /// `f` of the first of the two parts that a module's IR has, its `.ir.sig`. `None` where it has not two.
    fn with_sig<R>(
        &self,
        f: impl FnOnce(&Md<'_>) -> Result<R, String>,
    ) -> Result<Option<R>, String> {
        match self {
            Src::Image(img) => {
                let [sig, _] = img.parts() else {
                    return Ok(None);
                };
                let md = ModuleData::read(img, sig.root()).map_err(|e| wrong_in(img, &e))?;
                f(&Md::File(img, &md)).map(Some)
            }
            Src::Pack(src, row) => {
                let Some(part) = src.sig_part(*row) else {
                    return Ok(None);
                };
                let (tt, values) = src.views()?;
                let r = Ref::Value(part.entries);
                f(&Md::Pack(PackObj::new(src, tt, values, r), part)).map(Some)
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
    /// [`Src::wrong`] of its source.
    fn wrong(&self, what: &dyn std::fmt::Display) -> String {
        match self {
            Md::File(img, _) => wrong_in(img, what),
            Md::Pack(o, _) => o.src.wrong(what),
        }
    }

    fn is_module(&self) -> bool {
        match self {
            Md::File(_, md) => md.is_module,
            Md::Pack(_, part) => part.is_module,
        }
    }

    /// Whether this is IR that `leanir` wrote: every extension's entries, where `lean` writes the three lists of
    /// `exportIREntries`; or a pack of the code alone. Its list of `[init]` declarations is empty, whatever the module
    /// has.
    fn is_leanirs(&self) -> bool {
        match self {
            Md::File(_, md) => md.is_module && md.entries.len() > 3,
            Md::Pack(o, _) => o.src.is_code(),
        }
    }

    /// The entries of the extension `ext` (`ext_entries`).
    fn entries(&self, ext: CodeExt) -> Result<Vec<At>, String> {
        match self {
            Md::File(img, md) => Ok(entries(img, md, ext)?.into_iter().map(At::Ptr).collect()),
            Md::Pack(o, _) => {
                let e = |e: crate::decode::DecodeError| self.wrong(&e);
                let (want, mut found) = (Name::from(ext.name()), Vec::new());
                for pair in o.array().map_err(e)? {
                    let Ref::Name(name) = pair.field(0).map_err(e)?.r else {
                        return Err(self.wrong(&"entries of an extension without a name"));
                    };
                    if o.tt.is_name(name, &want).map_err(|e| self.wrong(&e))? {
                        found.push(pair.field(1).map_err(e)?);
                    }
                }
                let found = crate::load::only(found.into_iter(), ext).map_err(e)?;
                let entries = found.map_or(Ok(Vec::new()), |o| o.array()).map_err(e)?;
                Ok(entries.into_iter().map(|e| AnyObj::Pack(e).at()).collect())
            }
        }
    }

    /// `f` of the object `at` of this module data's source.
    fn obj<R>(&self, at: At, f: impl FnOnce(AnyObj<'_>) -> R) -> Result<R, String> {
        match (self, at) {
            (Md::File(img, _), At::Ptr(ptr)) => Ok(f(AnyObj::File(FileObj { img, ptr }))),
            (Md::Pack(o, _), At::Row(r)) => Ok(f(AnyObj::Pack(o.with(r)))),
            _ => Err("an object of another source".into()),
        }
    }

    /// What `read` reads of the object `at` of this module data's source; an error names the file.
    fn read<R>(
        &self,
        at: At,
        read: impl FnOnce(AnyObj<'_>) -> crate::decode::Result<R>,
    ) -> Result<R, String> {
        self.obj(at, read)?.map_err(|e| self.wrong(&e))
    }

    /// The `(Name × Name)` entries of a parametric attribute.
    fn name_pairs(&self, ext: CodeExt, dec: &mut Decoder) -> Result<Vec<(Name, Name)>, String> {
        let mut out = Vec::new();
        for at in self.entries(ext)? {
            out.push(self.read(at, |o| {
                let mut f = |i| dec.name(o.field(i)?);
                Ok((f(0)?, f(1)?))
            })?);
        }
        Ok(out)
    }

    /// The names of its constants: what the module's source declares, and Lean's elaborator for it. A function that the
    /// compiler makes is none of them.
    fn constants(&self) -> Result<Vec<Name>, String> {
        match self {
            Md::File(img, md) => {
                let mut dec = Decoder::new();
                let name = |&ptr| dec.name(FileObj { img, ptr }).map_err(|e| self.wrong(&e));
                md.const_names.iter().map(name).collect()
            }
            Md::Pack(o, part) => o.src.constants(part),
        }
    }

    /// spec 015 FR40: the constructors of its inductive types.
    fn constructors(&self) -> Result<Vec<(Name, Constructor)>, String> {
        let (img, md) = match self {
            Md::File(img, md) => (*img, *md),
            Md::Pack(o, part) => return o.src.constructors(part),
        };
        let mut dec = Decoder::new();
        let mut constructors = |ptr| -> crate::decode::Result<Vec<(Name, Constructor)>> {
            let info = FileObj { img, ptr };
            let mut all = Vec::new();
            if info.tag()? == slean_pack::format::const_kind::INDUCT {
                // `InductiveVal`: the constant, its parameters and indices, `all`, `ctors`.
                let mut ctors = info.field(0)?.field(4)?;
                while !ctors.is_scalar() {
                    all.push(dec.name(ctors.field(0)?)?);
                    ctors = ctors.field(1)?;
                }
            }
            Ok(Constructor::number(all))
        };
        let all = md.constants.iter().map(|&c| constructors(c));
        let all = all.collect::<crate::decode::Result<Vec<_>>>();
        Ok(all.map_err(|e| self.wrong(&e))?.concat())
    }

    /// Imports, each with its flags `importAll`, `isExported` and `isMeta`.
    fn imports(&self, dec: &mut Decoder) -> Result<Vec<(Name, [bool; 3])>, String> {
        match self {
            Md::File(img, md) => {
                let import = |i: &slean_olean::Import| {
                    let n = dec.name(FileObj { img, ptr: i.module });
                    n.map(|n| (n, [i.import_all, i.is_exported, i.is_meta]))
                        .map_err(|e| self.wrong(&e))
                };
                md.imports.iter().map(import).collect()
            }
            Md::Pack(o, part) => {
                let all = slean_pack::adapter::imports_in(o.src.pack(), part.imports);
                let all = all.map_err(|e| self.wrong(&e))?.into_iter();
                Ok(all.map(|(module, how)| (module.into(), how)).collect())
            }
        }
    }
}

/// The attributes of a module's declarations that its `.olean` holds. Lean reads a declaration's
/// attribute from the entries of the module that declares it (`ParametricAttribute.getParam?`,
/// `TagDeclarationExtension.isTagged`: `getModuleIdxFor?`, then that module's entries), so a query
/// about a declaration reads its own module's, and the others are never read (spec 015 FR34: a
/// shim of four functions read every module of `Lean`'s closure).
#[derive(Default)]
struct Attrs {
    /// The `.olean`'s module-system flag.
    is_module: Option<bool>,
    /// `[builtin_init]` pairs, in attribute order.
    builtin_inits: Vec<(Name, Name)>,
    builtin_init: FxMap<Name, Name>,
    /// `[export]` names, in the order of the definitions' (errors name them: spec 010 FR81).
    exports: BTreeMap<Name, String>,
    /// Declarations marked `meta` (`Lean.metaExt`).
    meta: FxSet<Name>,
}

impl Module {
    /// The module `m`, whose IR is `img`, found in the directory `dir`, and the hashes of the names it declares.
    fn read(
        m: Name,
        dir: Option<PathBuf>,
        img: Src,
        olean: Olean,
        dec: &mut Decoder,
    ) -> Result<(Module, Vec<u64>), String> {
        let (decls, hashes, mut inits, package, imports, is_module, leanirs) = img
            .with_md(|md| {
                let decls = md.entries(CodeExt::Functions)?;
                let mut hashes = Vec::with_capacity(decls.len());
                for &at in &decls {
                    hashes.push(md.read(at, |o| name_obj_hash(o.field(0)?))?);
                }
                let inits = md.name_pairs(CodeExt::Init, dec)?;
                let mut package = None;
                if let Some(&at) = md.entries(CodeExt::Package)?.first() {
                    package = md.read(at, |o| match o.is_scalar() {
                        true => Ok(None),
                        false => o.field(0)?.string().map(Some),
                    })?;
                }
                let imports = md.imports(dec)?;
                let (is_module, leanirs) = (md.is_module(), md.is_leanirs());
                Ok((decls, hashes, inits, package, imports, is_module, leanirs))
            })
            .map_err(|e| format!("{m}: {e}"))?;
        if leanirs {
            let of_data = olean.with(&m, true, |md| md.name_pairs(CodeExt::Init, dec))?;
            inits = of_data.ok_or_else(|| {
                format!(
                    "{m}: its code was made after the module and doesn't say what the module initializes, and its .olean \
                     isn't there to say it"
                )
            })?;
        }
        let m = Module {
            name: m,
            dir,
            img,
            olean,
            package,
            is_module_ir: is_module,
            imports,
            inits,
            decls,
            attrs: OnceLock::new(),
            named_as_made: OnceLock::new(),
        };
        Ok((m, hashes))
    }

    /// Whether something of it couldn't be read, when it was asked for.
    fn has_failed(&self) -> bool {
        let made = self.named_as_made.get();
        self.attrs.get().is_some_and(Result::is_err) || made.is_some_and(Result::is_err)
    }

    /// Whether it was read of the packs that have the code `img` and the data `olean` ([`slean_pack::raw::Pack::key`]).
    fn is_in(&self, img: &Src, olean: &Olean) -> bool {
        let same = |(a, i): (&PackSrc, u32), (b, j): (&PackSrc, u32)| {
            a.pack_key() == b.pack_key() && i == j
        };
        let is_code = match (&self.img, img) {
            (Src::Pack(a, i), Src::Pack(b, j)) => same((a, *i), (b, *j)),
            _ => false,
        };
        let is_data = match (&self.olean, olean) {
            (Olean::Pack(a, i), Olean::Pack(b, j)) => same((a, *i), (b, *j)),
            _ => false,
        };
        is_code && is_data
    }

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
            .map(|&p| self.img.read(p, |o| o.field(0).and_then(|n| dec.name(n))))
            .collect()
    }

    /// [`crate::jit::JitEnv::is_closed_term`] of its declaration `f`: one with the name of a closed term, which isn't a
    /// constant that the module declares under such a name.
    fn is_closed_term(&self, f: &Name) -> bool {
        crate::jit::aot::named_as_closed_term(f) && !self.declares(f)
    }

    /// Whether `f`, which has a name such as the compiler gives to what it makes, is one of the module's constants all the same: its source
    /// declares it, or Lean's elaborator.
    fn declares(&self, f: &Name) -> bool {
        let as_made = |f: &Name| crate::jit::aot::named_as_closed_term(f) || f.made_for().is_some();
        let named = || {
            let names = self.with_olean(true, |md| md.constants())?.into_iter();
            Ok(names.flatten().filter(as_made).collect())
        };
        match self.named_as_made.get_or_init(named) {
            Ok(names) => names.contains(f),
            Err(e) => crate::interp::unreadable(e.clone()),
        }
    }

    /// [`Attrs`], read at first use.
    fn attrs(&self) -> Result<&Attrs, String> {
        self.attrs
            .get_or_init(|| self.read_attrs())
            .as_ref()
            .map_err(Clone::clone)
    }

    fn read_attrs(&self) -> Result<Attrs, String> {
        Ok(self.with_olean(false, Self::attrs_in)?.unwrap_or_default())
    }

    /// [`Olean::with`] of its `.olean`.
    fn with_olean<T>(
        &self,
        whole: bool,
        k: impl FnOnce(&Md<'_>) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        self.olean.with(&self.name, whole, k)
    }

    /// [`named`] of its files.
    fn named(&self) -> Result<Named, String> {
        named(&self.name, &self.img, &self.olean)
    }

    /// The attributes in the module data `md` (its `.olean`'s).
    fn attrs_in(md: &Md<'_>) -> Result<Attrs, String> {
        let mut dec = Decoder::new();
        let mut a = Attrs {
            is_module: Some(md.is_module()),
            ..Attrs::default()
        };
        for (d, i) in md.name_pairs(CodeExt::BuiltinInit, &mut dec)? {
            a.builtin_init.insert(d.clone(), i.clone());
            a.builtin_inits.push((d, i));
        }
        for (d, e) in md.name_pairs(CodeExt::Export, &mut dec)? {
            a.exports
                .insert(d, e.last_str().unwrap_or_default().to_string());
        }
        for at in md.entries(CodeExt::Meta)? {
            a.meta.insert(md.read(at, |o| dec.name(o))?);
        }
        Ok(a)
    }
}

/// spec 015 FR78: the functions that the module data `md` names where Lean's compiler takes names from it: in the compiled
/// bodies that others inline and specialize, in `@[implemented_by f]`, and in the theorems of `@[csimp]`.
fn named_in(md: &Md<'_>) -> Result<FxSet<Name>, String> {
    let (mut names, mut dec) = (FxSet::default(), Decoder::new());
    for ext in NAMING {
        for at in md.entries(ext)? {
            md.obj(at, |entry| named_in_entry(ext, entry, &mut dec, &mut names))?
                .map_err(|e| md.wrong(&format!("{}: {e}", Name::from(ext.name()))))?;
        }
    }
    Ok(names)
}

/// The extensions whose entries name functions that Lean's compiler writes into other modules' code ([`named_in_entry`]).
const NAMING: [CodeExt; 4] = [
    CodeExt::Base,
    CodeExt::Mono,
    CodeExt::ImplementedBy,
    CodeExt::CSimp,
];

/// Adds to `names` the functions that `entry` names, one of a module's entries of the extension `ext` ([`NAMING`]).
fn named_in_entry<V: View>(
    ext: CodeExt,
    entry: V,
    dec: &mut Decoder,
    names: &mut FxSet<Name>,
) -> crate::decode::Result<()> {
    let of = match ext {
        // `(declName, implName)`
        CodeExt::ImplementedBy => entry,
        // `ScopedEnvExtension.Entry`: `global entry` or `scoped ns entry`; `CSimp.Entry`: `fromDeclName`, `toDeclName`, `thmName`
        CodeExt::CSimp => entry.field(entry.tag()? as usize)?,
        _ => return named_in_body(entry, dec, names),
    };
    names.insert(dec.name(of.field(1)?)?);
    Ok(())
}

/// Adds to `names` the functions that the body of `decl` names, an `LCNF.Decl` before its `impure` phase. (Of
/// src/Lean/Compiler/LCNF/Basic.lean, the same in Lean v4.33.1 to v4.37.0.)
fn named_in_body<V: View>(
    decl: V,
    dec: &mut Decoder,
    names: &mut FxSet<Name>,
) -> crate::decode::Result<()> {
    // `Decl`: its signature, its `value`, `inlineAttr?`. `DeclValue.code` comes before `extern`.
    let value = decl.field(1)?;
    if value.tag()? != 0 {
        return Ok(());
    }
    let mut todo = vec![value.field(0)?];
    while let Some(mut code) = todo.pop() {
        loop {
            // `Code`: `let`, `fun`, `jp`, `jmp`, `cases`, `return`, `unreach`
            match code.tag()? {
                0 => {
                    // `LetDecl`: `fvarId`, `binderName`, `type`, `value`, of which `LetValue.const` names a function
                    let v = code.field(0)?.field(3)?;
                    if !v.is_scalar() && v.tag()? == 3 {
                        names.insert(dec.name(v.field(0)?)?);
                    }
                }
                // `FunDecl`: `fvarId`, `binderName`, `params`, `type`, `value`
                1 | 2 => todo.push(code.field(0)?.field(4)?),
                4 => {
                    // `Cases`: `typeName`, `resultType`, `discr`, `alts`; `Alt`: `alt ctorName params code`, `ctorAlt info code`,
                    // `default code`
                    for alt in code.field(0)?.field(3)?.array()? {
                        todo.push(alt.field(2usize.saturating_sub(alt.tag()? as usize))?);
                    }
                    break;
                }
                3 | 5 | 6 => break,
                tag => {
                    let e = format!("code of an unknown kind {tag}");
                    return Err(crate::decode::DecodeError(e));
                }
            }
            code = code.field(1)?;
        }
    }
    Ok(())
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
    /// spec 035 FR49: whether its code can use one of `Lean`'s modules as a program runs (`usesModuleFrom`), which isn't one of these
    /// itself. All of `Lean` is initialized then, which takes 60 ms.
    pub uses_lean: bool,
    /// spec 023 FR120: the modules that its run-time initializer initializes beside its imports without `meta`, each with its package
    /// ([`crate::late_modules`]).
    pub beside: Vec<(Name, Option<String>)>,
}

/// A module's declaration names, sorted by name, each once.
fn sorted_decls(mut ds: Vec<Name>) -> Vec<Name> {
    ds.sort_by_cached_key(|n| n.to_string());
    ds.dedup();
    ds
}

/// See [`FileEnv::places`].
const NOT_HERE: u32 = u32::MAX;

fn get(places: &[u32], n: Number) -> Option<usize> {
    let at = *places.get(n as usize)?;
    (at != NOT_HERE).then_some(at as usize)
}

fn set(places: &mut Vec<u32>, n: Number, at: usize) {
    let n = n as usize;
    if n >= places.len() {
        places.resize(n + 1, NOT_HERE);
    }
    places[n] = at as u32;
}

pub struct FileEnv {
    mods: Vec<Arc<Module>>,
    /// The declarations of those that it has read itself, and the place in `mods` of each of these, by its number there.
    own: Declared,
    own_places: Vec<u32>,
    /// spec 015 FR107: where it asks for modules: others may have read them. When it began; and whether it looks at each module's files as it
    /// takes it.
    table: Arc<Modules>,
    since: Time,
    looks: bool,
    /// The place of each module of the table, by its number there; [`NOT_HERE`] of one that this environment hasn't got.
    places: Vec<u32>,
    /// What it took that others have: modules, and the directories that some of them are in.
    taken: Vec<Arc<Kept<(Number, Arc<Module>)>>>,
    taken_dirs: Vec<Arc<Kept<PathBuf>>>,
    /// The directory of each search path that the modules of a package are in, with one of them.
    dirs: Vec<(Vec<PathBuf>, Name, PathBuf)>,
    /// The names of its modules, and of those whose imports are being added.
    names: FxSet<Name>,
    /// Those that were read before it comes to them, or why one can't be ([`FileEnv::reads_with_its_imports`]).
    read: FxMap<Name, Result<GotModule, String>>,
    /// `[init]` declarations → their initializer (anonymous for `IO Unit` initializers).
    init: FxMap<Name, Name>,
    /// Modules in import order (dependencies first), with their `[init]` pairs.
    pub module_order: Vec<(Name, Vec<(Name, Name)>)>,
    main_returns_uint32: bool,
    codes: RwLock<FxMap<FnId, Option<Arc<Code>>>>,
    /// The declarations decoded so far: the compiler reads each callee's many times.
    decoded: RwLock<FxMap<Name, Option<Arc<Decl>>>>,
    reg: OnceLock<usize>,
    /// This environment, once shared ([`FileEnv::into_env`]): for compiling code just in time.
    me: OnceLock<std::sync::Weak<FileEnv>>,
    /// spec 015 FR40: the packs of several modules that some of its are in, whose index says what a constructor is
    /// ([`PackSrc::constructors_named`]), each once, in the modules' order.
    indexed: Vec<Arc<PackSrc>>,
    /// spec 015 FR74: the directory of Lean's own library, the one `Init.Prelude` is in: its modules are the
    /// library's, whatever a package calls its own.
    library: Option<PathBuf>,
    /// spec 015 FR40: the constructors asked for ([`FileEnv::constructor`]).
    constructors: RwLock<FxMap<Name, Option<Constructor>>>,
    /// Those of the modules that no package pack holds, read when a constructor isn't in one.
    others: OnceLock<Result<FxMap<Name, Constructor>, String>>,
}

/// Whether the `main` of the module whose `.olean` is `o` returns `IO UInt32`; `None` when it has
/// no `main`.
fn olean_main_returns_uint32(o: &Image) -> Result<Option<bool>, String> {
    let md = ModuleData::read(o, o.root()).map_err(|e| wrong_in(o, &e))?;
    for (i, &n) in md.const_names.iter().enumerate() {
        if o.name_is(n, name!("main")).map_err(|e| wrong_in(o, &e))? {
            return type_returns_uint32(FileObj {
                img: o,
                ptr: md.constants[i],
            })
            .map(Some)
            .map_err(|e| wrong_in(o, &e));
        }
    }
    Ok(None)
}

/// [`Src::wrong`] of the files that `img` is of: the last one has all of a module's data, or its code.
fn wrong_in(img: &Image, what: &dyn std::fmt::Display) -> String {
    let file = img.parts().last().map_or(Path::new(""), |part| part.path());
    format!("failed to read '{}': {what}", file.display())
}

fn err<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> String + '_ {
    move |e| format!("{}: {e}", path.display())
}

/// The image of the files `paths` (a chain [`Image::open_chain`] opens), opened once for every
/// environment of the process that holds it at the same time (spec 035 FR10: Lake links a
/// package's executables at once, each shim opening `Lean`'s 2,600 IR files, 350 MB mapped and
/// read once per executable), outside the lock of the images (spec 015 FR55). An image is kept
/// while an environment holds it, and opened again once a file of it changed (a rebuilt module).
/// (A loose file's version is no word for its bytes where the kernel doesn't vouch for them, spec 011 FR33. Here nothing is
/// kept beyond the mapping, which shows what the file holds.)
fn shared_image(
    paths: &[PathBuf],
    open: impl FnOnce() -> Result<Image, String>,
) -> Result<Arc<Image>, String> {
    type Id = Vec<Option<slean_olean::file::Version>>;
    static IMAGES: slean_base::open_cache::OpenCache<Vec<PathBuf>, Id, Image> =
        slean_base::open_cache::OpenCache::new(0);
    // (in the seconds after such a file was written its start tells nothing of the rest, as a pack's does)
    let version = |p: &PathBuf| {
        let file = slean_olean::file::open(p).ok()?;
        file.told().lasts().then(|| file.number())
    };
    let id: Id = paths.iter().map(version).collect();
    // A part that is no file (read out of an archive) has no identity to check, nor has one that was just written: not shared.
    if id.iter().any(Option::is_none) {
        return open().map(Arc::new);
    }
    IMAGES.get_or_open(paths.to_vec(), id, open)
}

/// The code in `ir`, a module's `.ir`: Lean's file and the `.ir.sig` beside it, which it refers to ([`shared_image`]), or
/// the pack that `leanir` writes there (spec 017 FR46).
fn open_ir(ir: &Path) -> Result<Src, String> {
    if slean_pack::adapter::holds_code(ir) {
        return Ok(Src::Pack(PackSrc::open(ir)?, 0));
    }
    open_lean_ir([Part::IrSig.beside(ir), ir.to_path_buf()])
}

/// The code in the `.olean` at `path`, of a module outside the module system.
fn open_olean(path: &Path) -> Result<Src, String> {
    let open = || Image::open_chain(&[path]).map_err(err(path));
    shared_image(&[path.to_path_buf()], open).map(Src::Image)
}

/// The code in Lean's files `paths`, a module's `.ir.sig` and `.ir`.
fn open_lean_ir(paths: [PathBuf; 2]) -> Result<Src, String> {
    let open = || Image::open_chain(&paths).map_err(err(&paths[1]));
    shared_image(&paths, open).map(Src::Image)
}

/// The code of a module in the files `sig` and `ir`, its `.ir.sig` and `.ir`, wherever they are: beside each other
/// ([`open_ir`]), or in Lake's artifact cache, where each has the hash of its contents for a name. One there
/// that has other contents by now is refused.
fn open_code(sig: &Path, ir: &Path) -> Result<Src, String> {
    if Part::IrSig.beside(ir) == sig || slean_pack::adapter::holds_code(ir) {
        return open_ir(ir);
    }
    for file in [sig, ir] {
        let hash = slean_pack::records::lake_hash(&std::fs::read(file).map_err(err(file))?);
        let name = file.file_name().unwrap_or_default().to_string_lossy();
        if !name.starts_with(&format!("{hash:016x}.")) {
            return Err(format!(
                "{}: not what Lake put there by that name (`lake cache clean` removes it)",
                file.display()
            ));
        }
    }
    open_lean_ir([sig.to_path_buf(), ir.to_path_buf()])
}

/// The entries of extension `ext` of the module data in `img`.
pub(crate) fn entries(img: &Image, md: &ModuleData, ext: CodeExt) -> Result<Vec<Ptr>, String> {
    match crate::load::ext_entries(img, md, ext).map_err(|e| wrong_in(img, &e))? {
        Some(arr) => Ok(img.array(arr).map_err(|e| wrong_in(img, &e))?.collect()),
        None => Ok(Vec::new()),
    }
}

/// The hash Lean caches in the name object `name` (`Name.hash`: the scalar field after the two
/// object fields of `str` and `num`).
fn name_obj_hash(name: AnyObj<'_>) -> crate::decode::Result<u64> {
    if name.is_scalar() {
        return Ok(slean_base::names::ANONYMOUS_HASH);
    }
    match name {
        AnyObj::File(name) => {
            let hash = name.img.obj(name.ptr).and_then(|o| o.scalar_u64(0));
            hash.map_err(|e| crate::decode::DecodeError(e.to_string()))
        }
        AnyObj::Pack(name) => name.name_obj_hash(),
    }
}

/// Whether the name object `o` is `n`, compared component by component from the last, without
/// decoding it, and by the hash that it holds.
fn name_obj_is<V: View>(mut o: V, n: &Name) -> crate::decode::Result<bool> {
    let whole = o;
    for part in n.parts().rev() {
        if o.is_scalar() || !o.with_last_part(|last| last == part)? {
            return Ok(false);
        }
        o = o.field(0)?;
    }
    if !o.is_scalar() || o.unbox() != 0 {
        return Ok(false);
    }
    let holds = if n.is_anonymous() {
        None
    } else {
        whole.name_hash()?
    };
    Ok(holds.is_none_or(|hash| hash == n.lean_hash()))
}

impl FileEnv {
    /// Loads the IR of the modules `roots` and of all their imports, each found where `dirs` says.
    pub fn open_modules(
        roots: &[Name],
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<FileEnv, String> {
        FileEnv::empty().with(roots, dirs)
    }

    /// spec 015 FR107: one that takes the modules of `table` as others have read them: [`FileEnv::is_as_its_files`] says of what's made
    /// of it whether it counts.
    pub fn among(table: &Arc<Modules>) -> FileEnv {
        FileEnv {
            table: table.clone(),
            since: table.begin(),
            ..FileEnv::empty()
        }
    }

    /// [`FileEnv::among`], which looks at each module's files as it takes it, and reads those that have been written since: it counts.
    pub fn among_as_they_are(table: &Arc<Modules>) -> FileEnv {
        let looks = true;
        FileEnv {
            looks,
            ..FileEnv::among(table)
        }
    }

    /// This one with the modules `roots` and all that they import, as [`FileEnv::open_modules`].
    fn with(
        mut self,
        roots: &[Name],
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<FileEnv, String> {
        for m in roots {
            self.load_module(m, dirs)?;
        }
        Ok(self)
    }

    /// spec 017 DEC-10: this environment with an executable's root module `root` (loaded
    /// last, after its imports), and with whether its `main` returns `IO UInt32`: from its `.olean`, or
    /// the pack holding it.
    pub fn executable(
        self,
        root: &Name,
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<FileEnv, String> {
        let mut env = self.with(std::slice::from_ref(root), dirs)?;
        let m = env
            .mods
            .last()
            .ok_or_else(|| format!("module {root} not found"))?;
        // (of a module of the module system whose `.ir` isn't there the `.olean` was read, which has none of its code)
        if let (true, Olean::Path(olean)) = (m.is_module_ir, &m.olean) {
            let ir = Part::Ir.beside(olean);
            if !ir.is_file() {
                return Err(format!("{}: not there", ir.display()));
            }
        }
        let returns = match &m.olean {
            Olean::Pack(src, row) => src.main_returns_uint32(*row)?,
            Olean::Path(p) => {
                let o = Image::open_chain(&[p]).map_err(err(p))?;
                olean_main_returns_uint32(&o).map_err(err(p))?
            }
            Olean::Open(o) => olean_main_returns_uint32(o).map_err(|e| format!("{root}: {e}"))?,
            Olean::Parts(_) | Olean::Missing => None,
        };
        env.main_returns_uint32 = returns.unwrap_or(false);
        Ok(env)
    }

    /// Whether `search_path` has the module `m`, as [`FileEnv::open_modules`] finds it.
    pub fn has_module(search_path: &[PathBuf], m: &Name) -> bool {
        find(search_path, m).is_ok_and(|place| place.is_some())
    }

    fn empty() -> FileEnv {
        FileEnv {
            mods: Vec::new(),
            own: Declared::default(),
            own_places: Vec::new(),
            table: Default::default(),
            since: 0,
            looks: false,
            taken: Vec::new(),
            read: FxMap::default(),
            taken_dirs: Vec::new(),
            dirs: Vec::new(),
            places: Vec::new(),
            names: FxSet::default(),
            init: FxMap::default(),
            module_order: Vec::new(),
            main_returns_uint32: false,
            codes: RwLock::new(FxMap::default()),
            decoded: RwLock::new(FxMap::default()),
            reg: OnceLock::new(),
            me: OnceLock::new(),
            indexed: Vec::new(),
            library: None,
            constructors: RwLock::default(),
            others: OnceLock::new(),
        }
    }

    /// Loads the IR of the module in `main` (an `.olean` of a non-module file, or a module's
    /// `.ir`) and of all its imports found under `search_path`.
    pub fn open(main: &Path, search_path: &[PathBuf]) -> Result<FileEnv, String> {
        let mut env = FileEnv::empty();
        let mut dec = Decoder::new();
        let (ir_img, olean_img) = if Part::Ir.is(main) {
            let olean = Part::Olean.beside(main);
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
                (open_ir(&Part::Ir.beside(main))?, Some(olean))
            } else {
                let img = Image::open_chain(&[main]).map_err(err(main))?;
                (Src::Image(Arc::new(img)), Some(olean))
            }
        };
        if let Some(o) = &olean_img
            && let Some(r) = olean_main_returns_uint32(o).map_err(err(main))?
        {
            env.main_returns_uint32 = r;
        }
        let imports = ir_img.with_md(|md| md.imports(&mut dec));
        // Imports first (depth-first, dependencies before dependents), then the main module.
        for (m, _) in imports.map_err(err(main))? {
            env.load_module(&m, search_path)?;
        }
        let olean = match olean_img {
            Some(o) => Olean::Open(o),
            None => Olean::Missing,
        };
        let main = Name::from(name!("_main"));
        let (main, hashes) = Module::read(main, None, ir_img, olean, &mut dec)?;
        env.push(main, hashes);
        Ok(env)
    }

    /// Adds the module `m`, where `dirs` says that it is, after all that it imports, each once.
    fn load_module(&mut self, m: &Name, dirs: &(impl ModuleDirs + ?Sized)) -> Result<(), String> {
        let table = self.table.clone();
        self.add(&table, m, dirs)
    }

    fn add(
        &mut self,
        table: &Modules,
        m: &Name,
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<(), String> {
        if !self.names.insert(m.clone()) {
            return Ok(());
        }
        let read = match self.read.remove(m) {
            Some(read) => read,
            None => {
                let dir = self.dir_of(table, dirs.of(m), m)?;
                match table.known(&dir, m, self.since_then()) {
                    Some(known) => Ok(known),
                    None => self.reads_with_its_imports(table, m, dirs),
                }
            }
        };
        match read? {
            Got::Kept(kept) => {
                let (number, module) = &kept.is;
                self.add_imports(table, module, dirs)?;
                let at = self.put(module.clone());
                set(&mut self.places, *number, at);
                self.taken.push(kept);
            }
            Got::Own((module, hashes)) => {
                self.add_imports(table, &module, dirs)?;
                self.push(module, hashes);
            }
        }
        Ok(())
    }

    /// The moment after which it has each module's files looked at, if it does.
    fn since_then(&self) -> Option<Time> {
        self.looks.then_some(self.since)
    }

    /// The module `m`, which nobody has read yet; and into [`FileEnv::read`] those that it imports, directly or not, but for what's below one that somebody has read. They're read on all threads that have
    /// nothing to do: the first object of a build reads each module of Lean's own that it imports, 2,300 of them. (What's wrong with one is said as [`FileEnv::add`] comes to it.)
    fn reads_with_its_imports(
        &mut self,
        table: &Modules,
        m: &Name,
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<GotModule, String> {
        let since = self.since_then();
        let mut asked = FxSet::default();
        let mut left = vec![m.clone()];
        while !left.is_empty() {
            let mut at = Vec::with_capacity(left.len());
            for m in left {
                match self.dir_of(table, dirs.of(&m), &m) {
                    Ok(dir) => at.push((dir.into_owned(), m)),
                    Err(why) => _ = self.read.insert(m, Err(why)),
                }
            }
            let read = desks::each(at.len(), |i| {
                let (dir, m) = &at[i];
                let known = table.known(dir, m, since);
                let is_new = known.is_none();
                (
                    known.map_or_else(|| table.module(dir, m, since), Ok),
                    is_new,
                )
            });
            left = Vec::new();
            for ((_, m), (read, is_new)) in at.into_iter().zip(read) {
                let module = match &read {
                    Ok(Got::Kept(kept)) => Some(&*kept.is.1),
                    Ok(Got::Own((module, _))) => Some(module),
                    Err(_) => None,
                };
                let imports = module.filter(|_| is_new).map_or(&[][..], |m| &m.imports);
                for (i, _) in imports {
                    let is_there = self.names.contains(i) || self.read.contains_key(i);
                    if !is_there && asked.insert(i.clone()) {
                        left.push(i.clone());
                    }
                }
                self.read.insert(m, read);
            }
        }
        self.read.remove(m).expect("it was read just now")
    }

    fn add_imports(
        &mut self,
        table: &Modules,
        m: &Module,
        dirs: &(impl ModuleDirs + ?Sized),
    ) -> Result<(), String> {
        for (i, _) in &m.imports {
            self.add(table, i, dirs)?;
        }
        Ok(())
    }

    /// The directory of `dirs` that an import looks for the module `m` in.
    fn dir_of<'a>(
        &mut self,
        table: &Modules,
        dirs: &'a [PathBuf],
        m: &Name,
    ) -> Result<std::borrow::Cow<'a, Path>, String> {
        if let [dir] = dirs {
            return Ok(dir.as_path().into());
        }
        let is_same = |of: &[PathBuf]| {
            let mut both = of.iter().zip(dirs);
            of.len() == dirs.len() && both.all(|(a, b)| a.as_os_str() == b.as_os_str())
        };
        let is_its = |(of, n, _): &&(Vec<PathBuf>, Name, PathBuf)| {
            n.parts().next() == m.parts().next() && is_same(of)
        };
        if let Some((.., dir)) = self.dirs.iter().find(is_its) {
            return Ok(dir.clone().into());
        }
        let dir = match table.dir(dirs, m, self.looks.then_some(self.since))? {
            Got::Kept(kept) => {
                self.taken_dirs.push(kept.clone());
                kept.is.clone()
            }
            Got::Own(dir) => dir,
        };
        self.dirs.push((dirs.to_vec(), m.clone(), dir.clone()));
        Ok(dir.into())
    }

    /// spec 015 FR107: whether what it has of each module's files is what they said at a moment since it began. Then what was made of
    /// it so far is what one makes who reads them all himself. (All are looked at, so that each one that isn't is read again for the next.)
    pub fn is_as_its_files(&self) -> bool {
        let (table, since) = (&self.table, self.since);
        let dirs = self
            .taken_dirs
            .iter()
            .filter(|kept| !table.is_since(kept, since));
        let modules = self
            .taken
            .iter()
            .filter(|kept| !table.is_since(kept, since));
        dirs.count() + modules.count() == 0
    }

    /// Adds the module `m`, read already, and the hashes of the names it declares.
    fn push(&mut self, m: Module, hashes: Vec<u64>) {
        self.names.insert(m.name.clone());
        let number = self.own.add(hashes);
        let at = self.put(Arc::new(m));
        set(&mut self.own_places, number, at);
    }

    /// Adds the module `m`, whose declarations are found where it was taken from. Its place.
    fn put(&mut self, m: Arc<Module>) -> usize {
        for (d, i) in &m.inits {
            self.init.insert(d.clone(), i.clone());
        }
        self.module_order.push((m.name.clone(), m.inits.clone()));
        // (dependencies first: every other module of the library imports it)
        if m.name == Name::from(name!("Init.Prelude")) {
            self.library = m.dir.clone();
        }
        if let Olean::Pack(src, _) = &m.olean
            && src.module_count() != 1
        {
            let is_known = self.indexed.iter().any(|of| Arc::ptr_eq(of, src));
            if !is_known {
                self.indexed.push(src.clone());
            }
        }
        self.mods.push(m);
        self.mods.len() - 1
    }

    /// Whether the module at `i` is of Lean's own library.
    fn is_leans(&self, i: usize) -> bool {
        let dir = &self.mods[i].dir;
        dir.is_some() && *dir == self.library
    }

    /// The module and `Decl` object of the declaration `f`, found by its name's hash: the first
    /// module loaded that declares it, as Lean's environment has it (`const2ModIdx`), and what that
    /// module declares last (`IR.addDecl` replacing a declaration's IR).
    fn find(&self, f: &Name) -> Option<(usize, At)> {
        let mut found = self.declared(f);
        let first = found.next()?;
        found
            .take_while(|(m, _)| *m == first.0)
            .last()
            .or(Some(first))
    }

    /// The declarations named `f` that modules hold: the module and the `Decl` object of each, in the
    /// modules' order.
    fn declared<'a>(&'a self, f: &'a Name) -> impl Iterator<Item = (usize, At)> + 'a {
        let named = self.with_hash(f.lean_hash()).into_iter();
        named.filter_map(move |(m, k)| {
            let md = &self.mods[m];
            let p = md.decls[k as usize];
            let is = md.img.read(p, |o| o.field(0)?.is_name(f));
            // (whoever goes by the names finds none for a name that can't be read)
            let is = is.unwrap_or_else(|e| crate::interp::unreadable(e));
            is.then_some((m, p))
        })
    }

    /// The declarations whose names have the hash `h`: the place of each one's module, and its own there, in order.
    fn with_hash(&self, h: u64) -> Vec<(usize, u32)> {
        let mut all = self.table.declared().with_hash(h, |n| get(&self.places, n));
        all.extend(self.own.with_hash(h, |n| get(&self.own_places, n)));
        all.sort_unstable();
        all
    }

    /// The names that have more than one declaration, each with the module of every one (spec 015 FR81): several modules
    /// declare one, of which each means one by such a name, or a module declares one twice. This environment knows one
    /// declaration of a name.
    pub fn declared_twice(&self) -> Result<Vec<(Name, Vec<Name>)>, String> {
        let mut dec = Decoder::new();
        let mut out = Vec::new();
        for h in self.table.declared().more_than_once(&self.own) {
            let same_hash = self.with_hash(h);
            let mut names: Vec<(Name, Vec<Name>)> = Vec::new();
            for (m, k) in same_hash {
                let md = &self.mods[m];
                let name = |o: AnyObj<'_>| o.field(0).and_then(|n| dec.name(n));
                let n = md.img.read(md.decls[k as usize], name)?;
                match names.iter_mut().find(|(f, _)| *f == n) {
                    Some((_, by)) => by.push(md.name.clone()),
                    None => names.push((n, vec![md.name.clone()])),
                }
            }
            out.extend(names.into_iter().filter(|(_, by)| by.len() > 1));
        }
        Ok(out)
    }

    /// spec 015 FR40: the constructor `c` of these modules: found through the index of the package pack that holds its
    /// module, or else among those of all other modules.
    fn find_constructor(&self, c: &Name) -> Result<Option<Constructor>, String> {
        let held = |src: &Arc<PackSrc>, row: u32| {
            let mut packed = self.mods.iter().filter_map(|m| match &m.olean {
                Olean::Pack(of, row) => Some((of, *row)),
                _ => None,
            });
            packed.any(|(of, r)| Arc::ptr_eq(of, src) && (r == row || r == WHOLE))
        };
        let mut indexed = Vec::new();
        for src in &self.indexed {
            let Some(named) = src.constructors_named(c)? else {
                continue;
            };
            indexed.push(src);
            if let Some(&(_, is)) = named.iter().find(|(row, _)| held(src, *row)) {
                return Ok(Some(is));
            }
        }
        let others = || {
            let mut all = FxMap::default();
            for m in &self.mods {
                let is_known = |src| indexed.iter().any(|of| Arc::ptr_eq(of, src));
                if !matches!(&m.olean, Olean::Pack(src, _) if is_known(src)) {
                    let of = m.with_olean(true, |md| md.constructors())?;
                    all.extend(of.unwrap_or_default());
                }
            }
            Ok(all)
        };
        let others = self.others.get_or_init(others).as_ref();
        Ok(others.map_err(Clone::clone)?.get(c).copied())
    }

    /// The module declaring `f`, if `f` is known.
    fn module_of(&self, f: &Name) -> Option<&Module> {
        self.find(f).map(|(m, _)| &*self.mods[m])
    }

    /// The attributes of the module declaring `f` (an interpreter error when its `.olean` cannot
    /// be read).
    fn attrs_of(&self, f: &Name) -> Option<&Attrs> {
        let m = self.module_of(f)?;
        Some(m.attrs().unwrap_or_else(|e| crate::interp::unreadable(e)))
    }

    /// The modules, in import order (dependencies first), with what compiling their
    /// initialization functions needs.
    pub fn module_infos(&self) -> Result<Vec<ModuleInfo>, String> {
        let by_name = self.module_index();
        let mut dec = Decoder::new();
        let mut names: Vec<Vec<Name>> = Vec::with_capacity(self.mods.len());
        for m in &self.mods {
            names.push(m.decl_names(&mut dec)?);
        }
        // A name declared by two modules is the first one's, as [`FileEnv::find`] finds it.
        let mut owner: FxMap<&Name, usize> = FxMap::default();
        for (i, ns) in names.iter().enumerate() {
            for n in ns {
                owner.entry(n).or_insert(i);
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
            .map(|(i, ds)| {
                let info = self.module_info(i, &by_name, ds)?;
                Ok(self.with_late_modules(i, &by_name, info))
            })
            .collect()
    }

    /// Each module's name, package and imports (with their flags `importAll`, `isExported` and `isMeta`), in import order:
    /// what opening the environment read, no declaration decoded and no `.olean` opened.
    pub fn module_headers(
        &self,
    ) -> impl Iterator<Item = (&Name, Option<&str>, &[(Name, [bool; 3])])> {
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
        let mut dec = Decoder::new();
        let mut out = Vec::new();
        for (i, m) in self.mods.iter().enumerate() {
            if !names.contains(&m.name) {
                continue;
            }
            let mut info = self.module_info(i, &by_name, Vec::new())?;
            let all = whole(&info);
            let exports = &m.attrs()?.exports;
            let ds: Vec<Name> = m
                .decl_names(&mut dec)?
                .into_iter()
                .filter(|n| all || exports.contains_key(n))
                // A name declared by two modules is the first one's, as `find` finds it.
                .filter(|n| self.find(n).is_some_and(|(j, _)| j == i))
                .collect();
            info.decls = sorted_decls(ds);
            out.push(match all {
                true => self.with_late_modules(i, &by_name, info),
                false => info,
            });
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

    /// `usesModuleFrom env Lean` in module `i`, which isn't `Lean`'s: whether what it imports for the time a program runs has a module of
    /// `Lean`'s ([`crate::meant::Part::at_run_time`]).
    fn uses_lean(&self, i: usize, by_name: &FxMap<&Name, usize>) -> Result<bool, String> {
        let (m, lean) = (&self.mods[i], Name::from(name!("Lean")));
        if lean.is_prefix_of(&m.name) {
            return Ok(false);
        }
        let mut imports = |m: &Name| Ok(by_name.get(m).map(|&j| self.mods[j].imports.clone()));
        let had = crate::meant::had(&m.name, !m.is_module_ir, &mut imports)?;
        let mut of = had.of.iter();
        Ok(of.any(|(m, part)| part.at_run_time && lean.is_prefix_of(m)))
    }

    /// Module `i`'s info, its declarations `decls`.
    fn module_info(
        &self,
        i: usize,
        by_name: &FxMap<&Name, usize>,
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
                .map(|(n, [_, _, meta])| {
                    let pkg = by_name.get(n).and_then(|&j| self.mods[j].package.clone());
                    (n.clone(), *meta, pkg)
                })
                .collect(),
            decls,
            inits: attrs
                .builtin_inits
                .iter()
                .map(|(d, i)| (d.clone(), i.clone(), true))
                .chain(m.inits.iter().map(|(d, i)| (d.clone(), i.clone(), false)))
                .collect(),
            meta: attrs.meta.clone(),
            uses_lean: self.uses_lean(i, by_name)?,
            beside: Vec::new(),
        })
    }

    /// `info` of module `i`, whose declarations are all listed, with what it initializes beside its imports ([`crate::late_modules`]).
    fn with_late_modules(
        &self,
        i: usize,
        by_name: &FxMap<&Name, usize>,
        mut info: ModuleInfo,
    ) -> ModuleInfo {
        // (Lean's own library has no such module: `xtask compiler-diff` compares the C of each)
        let has_meta = info.imports.iter().any(|(_, meta, _)| *meta);
        if !info.is_module || !has_meta || self.is_leans(i) {
            return info;
        }
        let uses = info.decls.iter().map(|d| {
            let mut used = Vec::new();
            if let Some(d) = crate::jit::JitEnv::body(self, d)
                && let Decl::Fdecl { body, .. } = &*d
            {
                body.callees(&mut used);
            }
            (d.clone(), used)
        });
        let own = crate::late_modules::Own {
            uses: uses.collect(),
            is_meta: &|f| info.meta.contains(f),
            is_declared: &|f| self.mods[i].declares(f),
        };
        let plain = info.imports.iter().filter(|(_, meta, _)| !meta);
        let plain = plain.map(|(m, _, _)| crate::code::intern(m));
        let late = crate::late_modules::read_unset(&Imported(self, by_name), plain, &own);
        // (all of `Lean` is initialized at once)
        let lean = Name::from(name!("Lean"));
        let (of_lean, beside): (Vec<Name>, Vec<Name>) =
            late.into_iter().partition(|m| lean.is_prefix_of(m));
        info.uses_lean |= !of_lean.is_empty();
        let with_package = |m: Name| {
            let package = self.mods[by_name[&m]].package.clone();
            (m, package)
        };
        info.beside = beside.into_iter().map(with_package).collect();
        info
    }

    /// Registers the environment so that stub closures can find it, and returns it.
    pub fn into_env(self) -> Arc<FileEnv> {
        let env = Arc::new(self);
        let i = register_env(env.clone());
        let _ = env.reg.set(i);
        let _ = env.me.set(Arc::downgrade(&env));
        env
    }

    /// The module that declares `f`, if `f` is known.
    pub fn declared_by(&self, f: &Name) -> Option<&Name> {
        self.module_of(f).map(|m| &m.name)
    }

    /// The package of the module defining `f`, if `f` is known.
    fn package_of(&self, f: &Name) -> Option<&str> {
        self.module_of(f).and_then(|m| m.package.as_deref())
    }

    /// The number of declarations, over all modules.
    pub fn num_decls(&self) -> usize {
        self.mods.iter().map(|m| m.decls.len()).sum()
    }

    /// The IR declaration of `f`.
    pub fn decl(&self, f: &Name) -> Option<Result<Decl, String>> {
        self.decl_by(f, |o| Decoder::new().decl(o, Some(f.clone())))
    }

    /// The same without its body, which isn't read: it's `⊥` there ([`Decoder::without_body`]). So whoever goes through the signatures of all functions needs no stack for the
    /// deepest body among them.
    pub fn without_body(&self, f: &Name) -> Option<Result<Decl, String>> {
        self.decl_by(f, |o| Decoder::new().without_body(o, Some(f.clone())))
    }

    fn decl_by(
        &self,
        f: &Name,
        read: impl FnOnce(AnyObj<'_>) -> crate::decode::Result<Decl>,
    ) -> Option<Result<Decl, String>> {
        self.find(f).map(|(m, p)| {
            let d = self.mods[m].img.read(p, read);
            d.map(|d| d.as_in_c(&|c| self.constructor(c)))
        })
    }

    /// spec 015 FR40: what the constructor `c` is by its declaration; none if these modules have no constructor of that
    /// name.
    fn constructor(&self, c: &Name) -> Option<Constructor> {
        if let Some(is) = self.constructors.read().unwrap().get(c) {
            return *is;
        }
        let is = self.find_constructor(c);
        let is = is.unwrap_or_else(|e| crate::interp::unreadable(e));
        self.constructors.write().unwrap().insert(c.clone(), is);
        is
    }
}

/// An environment of files, and its modules by their names, as [`crate::late_modules`] asks for them.
struct Imported<'a>(&'a FileEnv, &'a FxMap<&'a Name, usize>);

impl crate::late_modules::Imports for Imported<'_> {
    fn of(&self, m: FnId, _: bool, each: &mut dyn FnMut(Listed)) -> bool {
        let of = self.1.get(name_of(m)).map(|&j| &self.0.mods[j].imports);
        for (m, [_, _, meta]) in of.into_iter().flatten() {
            let (module, meta) = (intern(m), *meta);
            each(Listed { module, meta });
        }
        of.is_some()
    }
    fn module_of(&self, f: &Name) -> Option<FnId> {
        self.0.declared_by(f).map(intern)
    }
    fn decl(&self, f: &Name) -> Option<Arc<Decl>> {
        crate::jit::JitEnv::body(self.0, f)
    }
    fn is_set(&self, c: &Name) -> bool {
        self.0.has_init_attr(c)
    }
    fn is_closed_term(&self, f: &Name) -> bool {
        crate::jit::JitEnv::is_closed_term(self.0, f)
    }
    fn is_leans(&self, f: &Name) -> bool {
        self.0.stock_links(f)
    }
    fn is_meta(&self, f: &Name) -> bool {
        self.0.attrs_of(f).is_some_and(|a| a.meta.contains(f))
    }
    fn is_declared(&self, f: &Name) -> bool {
        self.0.module_of(f).is_some_and(|m| m.declares(f))
    }
}

impl crate::jit::JitEnv for FileEnv {
    fn is_closed_term(&self, f: &Name) -> bool {
        let m = self.module_of(f);
        m.map_or_else(
            || crate::jit::aot::named_as_closed_term(f),
            |m| m.is_closed_term(f),
        )
    }

    fn declared_in(&self, f: &Name) -> Option<Name> {
        self.declared_by(f).cloned()
    }

    fn body(&self, f: &Name) -> Option<Arc<Decl>> {
        if let Some(d) = self.decoded.read().unwrap().get(f) {
            return d.clone();
        }
        let d = match FileEnv::decl(self, f) {
            None => None,
            Some(Ok(d)) => Some(Arc::new(d)),
            Some(Err(e)) => crate::interp::unreadable(e),
        };
        self.decoded.write().unwrap().insert(f.clone(), d.clone());
        d
    }

    fn places(&self, m: &Name) -> Result<Places, String> {
        let module = self.mods.iter().find(|x| x.name == *m);
        module.map_or_else(|| Ok(Places::default()), |x| x.olean.starts(m))
    }
}

impl Env for FileEnv {
    fn code(&self, f: FnId) -> Option<Arc<Code>> {
        if let Some(c) = self.codes.read().unwrap().get(&f) {
            return c.clone();
        }
        let name = name_of(f);
        let code = self.find(&name).map(|(m, p)| {
            let decl = |o: AnyObj<'_>| Decoder::new().decl(o, Some(name.clone()));
            let code = self.mods[m]
                .img
                .read(p, decl)
                .and_then(|decl| compile(&decl));
            Arc::new(code.unwrap_or_else(|e| crate::interp::unreadable(e)))
        });
        // (the first of two threads that decoded it: a declaration has one code)
        let mut codes = self.codes.write().unwrap();
        codes.entry(f).or_insert(code).clone()
    }

    fn symbol_stem(&self, f: &Name) -> String {
        f.mangle(&slean_base::symbol::package_prefix(self.package_of(f)))
    }

    fn export_name(&self, f: &Name) -> Option<String> {
        self.attrs_of(f)?.exports.get(f).cloned()
    }

    fn jit_compile(&self, code: &Code, known: &crate::interp::KnownCodes<'_>) {
        if let Some(me) = self.me.get().and_then(|w| w.upgrade()) {
            crate::jit::compile_hot(me, code, known);
        }
    }

    fn is_fixed(&self, code: &Code, most: u64) -> Option<bool> {
        crate::fixed::is_fixed_within(self, code, most)
    }

    fn extern_boxed(&self, code: &Code) -> Option<usize> {
        let me = self.me.get().and_then(|w| w.upgrade())?;
        crate::jit::compile_extern_boxed(me, code)
    }

    fn stock_links(&self, f: &Name) -> bool {
        self.find(f).is_some_and(|(m, _)| self.is_leans(m))
    }

    fn is_look(&self, f: &Name) -> bool {
        let is_declared = |f: &Name| self.module_of(f).is_some_and(|m| m.declares(f));
        crate::numbers::is_look(f, |g| self.stock_links(g), is_declared)
    }

    fn has_init_attr(&self, f: &Name) -> bool {
        // `getInitFnNameFor?`: `[builtin_init]` or `[init]` with an initializer (not `IO Unit`).
        let with_fn = |i: Option<&Name>| i.is_some_and(|i| !i.is_anonymous());
        with_fn(self.init.get(f)) || with_fn(self.attrs_of(f).and_then(|a| a.builtin_init.get(f)))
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

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 011 FR33: a loose file that was written a moment ago is opened anew for each that asks, where nobody can say whether it's still
    /// written; some seconds later it's one image, for as long as somebody has it.
    #[cfg(target_os = "linux")]
    #[test]
    fn a_new_loose_file_is_not_shared() {
        let dir = Path::new("/dev/shm");
        if !dir.is_dir() {
            return;
        }
        let path = dir.join(format!("slean-loose-{}.ir", std::process::id()));
        std::fs::write(&path, [7; 9000]).unwrap();
        let opened = std::cell::Cell::new(0);
        let get = || {
            let open = || {
                opened.set(opened.get() + 1);
                Image::from_parts(vec![]).map_err(|e| e.to_string())
            };
            shared_image(std::slice::from_ref(&path), open).unwrap()
        };
        let new = [get(), get()];
        assert_eq!(opened.get(), 2);
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(200));
        let later = [get(), get()];
        assert_eq!(opened.get(), 3);
        assert!(Arc::ptr_eq(&later[0], &later[1]) && !Arc::ptr_eq(&new[0], &later[0]));
        std::fs::remove_file(&path).unwrap();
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
        let Ok(sysroot) = slean_test_env::stock_toolchain() else {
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
                let img = Image::open_module(&lib.join("Init").join(olean)).unwrap();
                let pack =
                    slean_pack::adapter::module_pack(&name!("Main").into(), &img, None, vec![])
                        .unwrap();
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
    /// an edited module writes one of its own beside it. (The package's was read first: programs kept
    /// the code from before the edit, Dec 21.)
    #[test]
    fn a_module_built_since_its_package_s_pack_is_its_own() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let tmp = std::env::temp_dir().join(format!("slean-ir-own-pack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let d = tmp.join("p/.lake/build/lib/lean");
        std::fs::create_dir_all(&d).unwrap();
        // Two versions of `P.M`: what `Init.Coe` holds, then what `Init.Data.Fin.Basic` does.
        let version = |olean: &str| {
            let img = Image::open_module(&lib.join("Init").join(olean)).unwrap();
            slean_pack::adapter::module_pack(&name!("P.M").into(), &img, None, vec![]).unwrap()
        };
        let first = slean_pack::raw::Pack::of_bytes(version("Coe.olean")).unwrap();
        let package = slean_pack::merge::packages_of([("p", &first)]).unwrap();
        std::fs::write(d.join(slean_pack::cdn::install::PACK_FILE), package).unwrap();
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
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 015 FR40: a constructor's place in its type, and how many that has, are what the module that declares it says,
    /// read from Lean's files, from a module's own pack and through the index of a package's; one of a module that
    /// isn't imported is none here, though the package's pack holds it, and neither is a type.
    #[test]
    fn a_type_has_the_constructors_it_is_declared_with() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let tmp = std::env::temp_dir().join(format!("slean-ir-types-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let packed = |m: &str, olean: &str| {
            let img = Image::open_module(&lib.join("Init").join(olean)).unwrap();
            slean_pack::adapter::module_pack(&Name::from_dotted(m), &img, None, vec![]).unwrap()
        };
        let of = |m: &str, dir: &Path| {
            let search = [dir.to_path_buf(), lib.clone()];
            let env = FileEnv::open_modules(&[Name::from_dotted(m)], &search).unwrap();
            let named = [
                "Bool.true",
                "Option.none",
                "Lean.Syntax.ident",
                "ForInStep.done",
                "Option",
                "id",
            ];
            named.map(|c| env.constructor(&Name::from_dotted(c)))
        };
        let is = |cidx, of| Some(Constructor { cidx, of });
        let prelude = [is(1, 2), is(0, 2), is(3, 4), None, None, None];
        let core = [is(1, 2), is(0, 2), is(3, 4), is(0, 2), None, None];
        assert_eq!(of("Init.Prelude", &tmp), prelude);
        assert_eq!(of("Init.Core", &tmp), core);
        let (own, package) = (tmp.join("own"), tmp.join("p/.lake/build/lib/lean"));
        std::fs::create_dir_all(own.join("P")).unwrap();
        std::fs::create_dir_all(&package).unwrap();
        let modules = [("P.M", "Prelude.olean"), ("P.N", "Core.olean")].map(|(m, o)| {
            let pack = packed(m, o);
            let file = own.join(format!("{}.slean", m.replace('.', "/")));
            std::fs::write(file, &pack).unwrap();
            slean_pack::raw::Pack::of_bytes(pack).unwrap()
        });
        let both = modules.each_ref().map(|m| ("p", m));
        let both = slean_pack::merge::packages_of(both).unwrap();
        std::fs::write(package.join(slean_pack::cdn::install::PACK_FILE), both).unwrap();
        for dir in [&own, &package] {
            assert_eq!(of("P.M", dir), prelude, "{dir:?}");
            assert_eq!(of("P.N", dir), core, "{dir:?}");
        }
        // (each constructor of both by its name alone, as its type lists it, and nothing for any other constant)
        let src = PackSrc::open(&package.join(slean_pack::cdn::install::PACK_FILE)).unwrap();
        let mut seen = 0;
        for row in 0..src.module_count() {
            let part = src.whole_part(row).unwrap();
            let listed: FxMap<Name, Constructor> =
                src.constructors(part).unwrap().into_iter().collect();
            for c in src.constants(part).unwrap() {
                let named = src.constructors_named(&c).unwrap().unwrap();
                let is = listed.get(&c).map(|is| (row, *is));
                assert_eq!(named, is.into_iter().collect::<Vec<_>>(), "{c}");
            }
            seen += listed.len();
        }
        assert!(seen > 100, "{seen}");
        let _ = std::fs::remove_dir_all(&tmp);
    }

    /// spec 014 FR78, spec 017 FR50: code from a pack knows a function by the whole of its name, as code from the `.olean` does:
    /// `F` with a number that a word of Lean's has no room for (2^63), one that 64 bits have none for (2^64), and the text of it.
    #[test]
    fn a_packs_code_names_functions_with_long_numbers() {
        const TEXT: &str = "
import Lean
open Lean Meta
def fn (body : Expr) : Expr := .lam `n (.const ``Nat []) body .default
def put (name : Name) (body : Expr) : MetaM Unit := do
  let type ← mkArrow (.const ``Nat []) (.const ``Nat [])
  let decl := .defnDecl { name, levelParams := [], type, value := fn body, hints := .opaque, safety := .safe }
  addDecl decl
  setInlineAttribute name .noinline
  compileDecl decl
def names : List Name := [.num `F (2 ^ 63), .num `F (2 ^ 64), .str `F (toString (2 ^ 64)), .num `F 0]
run_meta do
  for (name, i) in names.zipIdx do
    put name (mkApp2 (.const ``Nat.add []) (.bvar 0) (mkRawNatLit (100 + i)))
  put `uses (names.foldl (fun n f => .app (.const f []) n) (.bvar 0))
";
        let Some(sysroot) = slean_test_env::stock_toolchain().ok() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-ir-long-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("pack")).unwrap();
        std::fs::write(d.join("M.lean"), TEXT).unwrap();
        let mut lean = std::process::Command::new(sysroot.join("bin/lean"));
        lean.args(["-o", "M.olean", "M.lean"]).current_dir(&d);
        assert!(lean.status().unwrap().success());
        let img = Image::open_module(&d.join("M.olean")).unwrap();
        let m: Name = name!("M").into();
        let pack = slean_pack::adapter::module_pack(&m, &img, None, vec![]).unwrap();
        std::fs::write(d.join("pack/M.slean"), pack).unwrap();
        let env = |dir: PathBuf| {
            FileEnv::open_modules(std::slice::from_ref(&m), &[dir, lib.clone()]).unwrap()
        };
        let (olean, pack) = (env(d.clone()), env(d.join("pack")));
        let long = ["9223372036854775808", "18446744073709551616"];
        let functions = [long[0], long[1], &format!("«{}»", long[1]), "0"]
            .map(|last| Name::printed(&format!("F.{last}")));
        for f in functions.iter().chain([&name!("uses").into()]) {
            let decl = |env: &FileEnv| FileEnv::decl(env, f).expect("declared").unwrap();
            assert_eq!(decl(&pack), decl(&olean), "{f}");
        }
        let Decl::Fdecl { body, .. } = FileEnv::decl(&pack, &name!("uses").into())
            .unwrap()
            .unwrap()
        else {
            panic!("uses");
        };
        let called = body.instrs.iter().filter_map(|i| match i {
            crate::types::Instr::Vdecl(_, _, crate::types::Expr::Fap(f, _)) => Some(f.clone()),
            _ => None,
        });
        assert_eq!(called.collect::<Vec<_>>(), functions);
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
        // (what was just written may be being written)
        std::thread::sleep(slean_base::file::SETTLED + std::time::Duration::from_millis(100));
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
        // Stored over with as many bytes, its time put back (spec 011 FR33. Red first: the image before was used.) Windows lets nobody do that while it's mapped.
        #[cfg(unix)]
        {
            slean_test_env::store_over(&ir, &std::fs::read(&ir).unwrap());
            let e = FileEnv::open_modules(std::slice::from_ref(&prelude), &search).unwrap();
            assert!(!Arc::ptr_eq(c.mods[0].image(), e.mods[0].image()));
        }
        // Kept only while an environment holds it.
        let weak = Arc::downgrade(c.mods[0].image());
        drop((a, b, c));
        assert!(weak.upgrade().is_none());
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 FR46: a module's code in the pack that `leanir` writes at its `.ir` is what Lean's files hold, and its
    /// `[init]` declarations are what its data says, whatever the code does.
    #[test]
    fn a_modules_code_is_read_from_leanirs_pack() {
        let Some(sysroot) = slean_test_env::stock_lean() else {
            return;
        };
        let lib = sysroot.join("lib").join("lean");
        let d = std::env::temp_dir().join(format!("slean-ir-code-pack-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("Init/System")).unwrap();
        // (a module of functions, and one with `initialize`)
        let modules = ["Init/Prelude", "Init/System/IO"];
        for m in modules {
            let file = |dir: &Path, x: &str| dir.join(format!("{m}.{x}"));
            for x in ["olean", "olean.server", "olean.private"] {
                std::fs::copy(file(&lib, x), file(&d, x)).unwrap();
            }
            let img = Image::open_chain(&[file(&lib, "ir.sig"), file(&lib, "ir")]).unwrap();
            let module = modname::of_path(Path::new(m)).unwrap();
            let pack = slean_pack::adapter::code_pack(&module, &img).unwrap();
            std::fs::write(file(&d, "ir"), pack).unwrap();
        }
        let io = Name::from_dotted("Init.System.IO");
        /// The directory of the modules in it, and of all others.
        struct Dirs([PathBuf; 1], [PathBuf; 1]);
        impl ModuleDirs for Dirs {
            fn of(&self, m: &Name) -> &[PathBuf] {
                match modname::path(&self.0[0], m, Part::Ir).is_file() {
                    true => &self.0,
                    false => &self.1,
                }
            }
        }
        let io = std::slice::from_ref(&io);
        let lean = FileEnv::open_modules(io, std::slice::from_ref(&lib)).unwrap();
        let leanir = FileEnv::open_modules(io, &Dirs([d.clone()], [lib])).unwrap();
        let packs = |env: &FileEnv| {
            let of_pack = |m: &&Arc<Module>| matches!(m.img, Src::Pack(..));
            env.mods.iter().filter(of_pack).count()
        };
        assert_eq!((packs(&lean), packs(&leanir)), (0, modules.len()));
        let infos = |env: &FileEnv| format!("{:?}", env.module_infos().unwrap());
        assert!(infos(&lean) == infos(&leanir));
        // Without the data nobody knows its `[init]` declarations: they'd be left out.
        std::fs::remove_file(d.join("Init/Prelude.olean")).unwrap();
        let prelude = Name::from_dotted("Init.Prelude");
        let alone = FileEnv::open_modules(&[prelude], std::slice::from_ref(&d));
        let said = alone.err().unwrap_or_default();
        assert!(
            said.contains("Init.Prelude: its code was made after the module"),
            "{said}"
        );
        let _ = std::fs::remove_dir_all(&d);
    }

    /// spec 017 DEC-10: the info of some modules alone is what [`FileEnv::module_infos`] gives for them.
    #[test]
    fn infos_of_some_modules_are_those_of_all() {
        let Ok(sysroot) = slean_test_env::stock_toolchain() else {
            return;
        };
        let dirs = [sysroot.join("lib").join("lean")];
        let root = Name::from_dotted("Init.Data.Option.Basic");
        let env = FileEnv::open_modules(std::slice::from_ref(&root), &dirs).unwrap();
        let some = ["Init.Prelude", "Init.Data.Option.Basic"].map(Name::from_dotted);
        let shown = |i: &ModuleInfo| format!("{i:?}");
        let all = env.module_infos().unwrap();
        let all: Vec<_> = (all.iter().filter(|i| some.contains(&i.name)).map(shown)).collect();
        let of = env.module_infos_of(&some.into_iter().collect(), &|_| true);
        assert_eq!(of.unwrap().iter().map(shown).collect::<Vec<_>>(), all);
        assert_eq!(all.len(), 2);
    }
}
