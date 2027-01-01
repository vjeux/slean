//! spec 017 FR54: a pack's rows read as Lean objects by the IR's decoder ([`View`]), so that an
//! interpreter environment ([`crate::fileenv::FileEnv`]) reads the IR and the attributes of the
//! modules a pack holds from the pack itself, no `.olean` bytes made: a package pack of a
//! search-path directory (a release's `lib/lean/core.slean`, the CDN's `cdn.package.slean`) or a
//! module's own pack (`lean -o M.slean` under the pack writer).

use slean_base::name;
use slean_base::serial::Serial;
use slean_base::sync::OnceLock;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use slean_pack::adapter::PartInfo;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::{Pack, ValueView, Values};
use slean_pack::terms::TermTables;
use slean_term::{NameNumber, NameView};

use crate::abi;
use crate::decode::{DecodeError, Keeper, Result, View, last_part_by_fields};
use crate::name::Name;
use crate::types::Constructor;
use slean_base::names::Part;

/// A pack as the IR reads it, shared by the modules read from it.
pub struct PackSrc {
    pub path: PathBuf,
    pack: Arc<Pack>,
    /// Its part rows.
    parts: Vec<PartInfo>,
    serial: Serial,
    /// The names decoded from it, by their rows: each once for all the declarations read from it (spec 015 FR64), and
    /// gone with it, as a build may open a pack again and again.
    names: OnceLock<Box<[ManyNames]>>,
    /// What [`PackSrc::views`] gives, once asked for: they borrow `pack`.
    views: OnceLock<std::result::Result<Views<'static>, String>>,
}

/// The names of sixteen rows of a pack: Lean's has 2.4 million, of which a run reads a few thousand, here and there.
type SixteenNames = OnceLock<Box<[OnceLock<Name>; 16]>>;

/// Those of 4,096 rows.
type ManyNames = OnceLock<Box<[SixteenNames; 256]>>;

/// The term tables and the value table of a pack.
type Views<'a> = (TermTables<'a>, Values<'a>);

impl PackSrc {
    /// The pack at `path` (`slean_pack::install::open`), its parts read once a process while it is used,
    /// those of the 8 packs used last kept, read outside the lock of the packs (spec 015 FR55: a module loaded from a
    /// pack opens it, and fifty Lake threads waited fifteen minutes behind its parts read again
    /// under that lock, for every module of a Mathlib build).
    pub fn open(path: &Path) -> std::result::Result<Arc<PackSrc>, String> {
        let pack = slean_pack::install::open(path).map_err(|e| e.to_string())?;
        PackSrc::of(path, pack)
    }

    /// [`PackSrc::open`] of the `pack` that somebody has opened at `path`.
    pub fn of(path: &Path, pack: Arc<Pack>) -> std::result::Result<Arc<PackSrc>, String> {
        static PACKS: slean_base::open_cache::OpenCache<PathBuf, usize, PackSrc> =
            slean_base::open_cache::OpenCache::new(8);
        // (what is kept holds its pack: while it lives, no other pack is at that address)
        let at = Arc::as_ptr(&pack) as usize;
        PACKS.get_or_open(path.to_path_buf(), at, || {
            // (a module's own file is read and closed: a process may have thousands of them, spec 017 FR83)
            pack.hold()
                .map_err(|e| format!("failed to read '{}': {e}", path.display()))?;
            let parts = slean_pack::adapter::part_infos(&pack);
            Ok(PackSrc {
                path: path.to_path_buf(),
                parts: parts.map_err(|e| format!("failed to read '{}': {e}", path.display()))?,
                pack,
                serial: Serial::new(),
                names: OnceLock::new(),
                views: OnceLock::new(),
            })
        })
    }

    /// What tells this pack from every other of the process (one opened again has another).
    pub fn serial(&self) -> Serial {
        self.serial
    }

    pub fn pack(&self) -> &Pack {
        &self.pack
    }

    /// Which file it is ([`Pack::key`]).
    pub fn pack_key(&self) -> slean_pack::raw::Key {
        self.pack.key()
    }

    /// spec 017 FR74: what's said of what can't be read of this pack: which file it is, and what's wrong with it.
    pub fn wrong(&self, what: &dyn std::fmt::Display) -> String {
        format!("failed to read '{}': {what}", self.path.display())
    }

    /// Its term tables and value table, for [`PackObj`]s.
    pub fn views(&self) -> std::result::Result<&Views<'_>, String> {
        let views = self.views.get_or_init(|| {
            let e = |m: &dyn std::fmt::Display| self.wrong(m);
            // SAFETY: the views borrow the open file, which `pack` keeps where it is for as long as `self` lives; they are given out for no longer than a
            // borrow of `self`.
            let pack: &'static Pack = unsafe { &*Arc::as_ptr(&self.pack) };
            Ok((
                TermTables::of(pack).map_err(|x| e(&x))?,
                pack.values().map_err(|x| e(&x))?,
            ))
        });
        views.as_ref().map_err(Clone::clone)
    }

    /// The row of module `m` in this pack: a module pack's one module, or a package pack's
    /// module of that name.
    pub fn module_row(&self, m: &Name) -> std::result::Result<Option<u32>, String> {
        if self.pack.profile == slean_pack::format::Profile::Module as u8 {
            return Ok((self.module_count() == 1).then_some(0));
        }
        let row = slean_pack::held::row_of(&self.pack, m);
        row.map_err(|e| self.wrong(&e))
    }

    /// The name of its module `row`.
    pub fn module_name(&self, row: u32) -> std::result::Result<Name, String> {
        let (names, _) = self.views()?;
        let its = self
            .pack
            .modules()
            .and_then(|all| names.kept_name(all.get(row)?.name));
        its.map(Name::from).map_err(|e| self.wrong(&e))
    }

    /// Whether it's a module's code alone, which `leanir` wrote (spec 017 FR46).
    pub fn is_code(&self) -> bool {
        self.pack.profile == slean_pack::format::Profile::Code as u8
    }

    /// How many modules it holds.
    pub fn module_count(&self) -> u32 {
        self.pack.modules().map_or(0, |m| m.len())
    }

    /// spec 015 FR74: the value row of the IR declaration `f` of a package pack, with its body,
    /// whichever of the pack's modules declares it and whoever sees it (found through the pack's
    /// IRINDEX by the name's hash).
    pub fn ir_row(&self, f: &Name) -> std::result::Result<Option<u32>, String> {
        let e = |m: &dyn std::fmt::Display| self.wrong(m);
        let (tt, values) = self.views()?;
        let index = match slean_pack::index::IrIndex::of(&self.pack) {
            Err(slean_pack::raw::Error::Missing(_)) => return Ok(None),
            index => index.map_err(|x| e(&x))?,
        };
        for row in index.decls(f.lean_hash()).map_err(|x| e(&x))? {
            let name = values
                .get(row)
                .and_then(|d| d.field(0))
                .map_err(|x| e(&x))?;
            // (a function can be without a name, too)
            if let Some(n) = name.name()
                && tt.is_name(n, f).map_err(|x| e(&x))?
            {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }

    /// The row of a module of a package pack that has the constant `f` (found through its INDEX by the
    /// name's hash).
    pub fn module_of(&self, f: &Name) -> std::result::Result<Option<u32>, String> {
        let e = |m: &dyn std::fmt::Display| self.wrong(m);
        let (tt, _) = self.views()?;
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let index = slean_pack::index::Index::of(&self.pack).map_err(|x| e(&x))?;
        for row in index.consts(f.lean_hash()).map_err(|x| e(&x))? {
            let c = consts.get(row).map_err(|x| e(&x))?;
            if tt.is_name(c.name, f).map_err(|x| e(&x))? {
                return Ok(Some(c.module));
            }
        }
        Ok(None)
    }

    /// The part of module `row` that holds its IR: its last IR part (a module of the module
    /// system's `.ir`), else its first data part (a module outside it keeps its IR in its
    /// `.olean`).
    pub fn ir_part(&self, row: u32) -> Option<&PartInfo> {
        let mine = || self.parts.iter().filter(move |p| p.module == row);
        mine()
            .filter(|p| p.level >= 3)
            .max_by_key(|p| p.level)
            .or_else(|| mine().filter(|p| p.level < 3).min_by_key(|p| p.level))
    }

    /// The first IR part of module `row`: its `.ir.sig`'s.
    pub fn sig_part(&self, row: u32) -> Option<&PartInfo> {
        let level = slean_pack::format::Level::Ir as u8;
        let mut parts = self.parts.iter();
        parts.find(|p| p.module == row && p.level == level)
    }

    /// The first data part of module `row`: its `.olean`'s, where its attributes are.
    pub fn olean_part(&self, row: u32) -> Option<&PartInfo> {
        self.parts
            .iter()
            .filter(|p| p.module == row && p.level < 3)
            .min_by_key(|p| p.level)
    }

    /// The last data part of module `row`: with all its extensions' entries, those a module of the
    /// module system does not export too.
    pub fn whole_part(&self, row: u32) -> Option<&PartInfo> {
        self.parts
            .iter()
            .filter(|p| p.module == row && p.level < 3)
            .max_by_key(|p| p.level)
    }

    /// The names of the constants of the data part `part`.
    pub fn constants(&self, part: &PartInfo) -> std::result::Result<Vec<Name>, String> {
        let e = |m: &dyn std::fmt::Display| self.wrong(m);
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, _) = self.views()?;
        let name = |i| Ok(tt.kept_name(consts.get(i)?.name)?.into());
        let name = |i| name(i).map_err(|x: slean_pack::raw::Error| e(&x));
        (part.consts.0..part.consts.1).map(name).collect()
    }

    /// spec 015 FR40: the constructors named `c` that a package pack holds, each by the row of its module and what it is
    /// (found through its INDEX by the names' hashes), a module's once, though each of its data parts has it; none for a
    /// pack without an index.
    pub fn constructors_named(
        &self,
        c: &Name,
    ) -> std::result::Result<Option<Vec<(u32, Constructor)>>, String> {
        let Ok(index) = slean_pack::index::Index::of(&self.pack) else {
            return Ok(None);
        };
        let e = |m: &dyn std::fmt::Display| self.wrong(m);
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, values) = self.views()?;
        let mut found = Vec::new();
        for row in index.consts(c.lean_hash()).map_err(|x| e(&x))? {
            let k = consts.get(row).map_err(|x| e(&x))?;
            if k.kind != slean_pack::format::const_kind::CTOR
                || !tt.is_name(k.name, c).map_err(|x| e(&x))?
            {
                continue;
            }
            if found.iter().any(|(module, _)| *module == k.module) {
                continue;
            }
            // (its `extra` row: its type, which the same module declares, …)
            let ty = match values.get(k.extra).and_then(|x| x.field(0)) {
                Ok(Ref::Name(ty)) => tt.kept_name(ty).map_err(|x| e(&x))?,
                Ok(r) => return Err(e(&format!("a constructor's type {r:?}"))),
                Err(x) => return Err(e(&x)),
            };
            for row in index.consts(ty.lean_hash()).map_err(|x| e(&x))? {
                let t = consts.get(row).map_err(|x| e(&x))?;
                if t.module == k.module && tt.is_name(t.name, &ty).map_err(|x| e(&x))? {
                    let all = self.constructors_rows(&t)?;
                    let of = all.len() as u32;
                    let mut names = (0..).zip(all);
                    let place = names.find_map(|(cidx, name)| match tt.is_name(name, c) {
                        Ok(is) => is.then_some(Ok(cidx)),
                        Err(x) => Some(Err(e(&x))),
                    });
                    if let Some(cidx) = place.transpose()? {
                        found.push((k.module, Constructor { cidx, of }));
                        break;
                    }
                }
            }
        }
        Ok(Some(found))
    }

    /// The constructors of the inductive types of the data part `part`.
    pub fn constructors(
        &self,
        part: &PartInfo,
    ) -> std::result::Result<Vec<(Name, Constructor)>, String> {
        let consts = self.pack.consts();
        let consts = consts.map_err(|e| self.wrong(&e))?;
        let mut all = Vec::new();
        for i in part.consts.0..part.consts.1 {
            let c = consts.get(i);
            let c = c.map_err(|e| self.wrong(&e))?;
            all.extend(self.constructors_of(&c)?);
        }
        Ok(all)
    }

    /// The constructors of the constant `c`; none if it isn't an inductive type.
    fn constructors_of(
        &self,
        c: &slean_pack::format::ConstRow,
    ) -> std::result::Result<Vec<(Name, Constructor)>, String> {
        let (tt, _) = self.views()?;
        let name = |i: u32| {
            let name = tt.kept_name(i).map(Name::from);
            name.map_err(|e| self.wrong(&e))
        };
        let names = self.constructors_rows(c)?.into_iter().map(name);
        Ok(Constructor::number(
            names.collect::<std::result::Result<_, _>>()?,
        ))
    }

    /// [`PackSrc::constructors_of`] by the rows of their names in the pack. A `case` asks for each constructor that it names
    /// ([`PackSrc::constructors_named`]), so that one on a type of `n` made `n * n` names until Dec 25 2026, only to compare them:
    /// the first request of Lean's HTTP server, whose status codes are 64 constructors, waited 50 ms for that.
    fn constructors_rows(
        &self,
        c: &slean_pack::format::ConstRow,
    ) -> std::result::Result<Vec<u32>, String> {
        if c.kind != slean_pack::format::const_kind::INDUCT {
            return Ok(Vec::new());
        }
        let wrong = |what: &dyn std::fmt::Display| self.wrong(what);
        let (_, values) = self.views()?;
        // (its `extra` row: the types declared with it, its constructors, …)
        let ctors = match values.get(c.extra).and_then(|x| x.field(1)) {
            Ok(Ref::Value(ctors)) => values.get(ctors),
            Ok(r) => return Err(wrong(&format!("constructors {r:?}"))),
            Err(e) => Err(e),
        };
        let ctors = ctors.map_err(|e| wrong(&e))?;
        let row = |i| match ctors.field(i) {
            Ok(Ref::Name(c)) => Ok(c),
            Ok(r) => Err(wrong(&format!("a constructor {r:?}"))),
            Err(e) => Err(wrong(&e)),
        };
        (0..ctors.len()).map(row).collect()
    }

    /// Whether module `row`'s `main` (a constant of its first data part) returns `IO UInt32`, as
    /// `interp::type_returns_uint32` reads a `.olean`'s: its type, past one arrow, applied to
    /// `UInt32`; `None` when it has no `main`.
    pub fn main_returns_uint32(&self, row: u32) -> std::result::Result<Option<bool>, String> {
        use slean_term::ExprView;
        let Some(part) = self.olean_part(row) else {
            return Ok(None);
        };
        let e = |m: &dyn std::fmt::Display| self.wrong(m);
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, _) = self.views()?;
        let main = Name::from(name!("main"));
        for i in part.consts.0..part.consts.1 {
            let c = consts.get(i).map_err(|x| e(&x))?;
            if !tt.is_name(c.name, &main).map_err(|x| e(&x))? {
                continue;
            }
            let mut ty = tt.expr(c.ty).map_err(|x| e(&x))?;
            if let ExprView::Pi(_, _, body, _) = ty {
                ty = tt.expr(body.0).map_err(|x| e(&x))?;
            }
            if let ExprView::App(_, arg) = ty
                && let ExprView::Const(n, _) = tt.expr(arg.0).map_err(|x| e(&x))?
            {
                let returns = tt.is_name(n.0, &name!("UInt32").into());
                return returns.map(Some).map_err(|x| e(&x));
            }
            return Ok(Some(false));
        }
        Ok(None)
    }
}

/// spec 015 FR40: the function `d` as stock Lean runs it: one of its own library's, which `leans` says, as C, any
/// other in its interpreter.
pub fn as_run(d: crate::types::Decl, leans: bool) -> crate::types::Decl {
    /// The pack of Lean's library, whose types those of its functions are; none where the library is in no pack.
    static LIBRARY: OnceLock<Option<Arc<PackSrc>>> = OnceLock::new();
    if !leans {
        return d;
    }
    let library = LIBRARY.get_or_init(|| {
        let core = slean_base::toolchain::Toolchain::loaded().ok()?.lib_dir();
        PackSrc::open(&core.join(slean_pack::install::CORE)).ok()
    });
    d.as_in_c(&|c| Some(library.as_ref()?.constructors_named(c).ok()??.first()?.1))
}

/// spec 015 FR64: the code of the pack's IR declaration at value row `d`, named `name`: its
/// signature decoded now and its body when it first runs, from the pack itself (no Lean object
/// made; its origin [`crate::code::PACK_ORIGIN`]). `None` when the row is no declaration of that
/// name: the row an import found need not hold it in a pack written at the path since. `names`: whose
/// functions the names in its body are. `is_extern`: whether it's an `@[extern]`, or what is seen of a
/// definition ([`crate::types::Decl::as_no_extern`]).
pub fn pack_decl_code(
    src: &Arc<PackSrc>,
    d: u32,
    name: Name,
    names: crate::code::Meaning<'_>,
    is_extern: bool,
) -> std::result::Result<Option<crate::code::Code>, String> {
    let (tt, values) = src.views()?;
    let its = values.get(d).and_then(|v| v.field(0));
    let its = its.map_err(|e| src.wrong(&e))?.name();
    let is_named = its.map(|n| tt.is_name(n, &name)).transpose();
    if is_named.map_err(|e| src.wrong(&e))? != Some(true) {
        return Ok(None);
    }
    let o = PackObj::new(src, tt, values, Ref::Value(d));
    let sig = crate::decode::Decoder::new()
        .decl_signature(o, Some(name))
        .map_err(|e| src.wrong(&e))?;
    let sig = match is_extern {
        true => sig,
        false => sig.as_no_extern(),
    };
    let (held, whose) = (src.clone(), src.clone());
    let decl_name = sig.name.clone();
    let decl = move || {
        let (tt, values) = held.views()?;
        let o = PackObj::new(&held, tt, values, Ref::Value(d));
        crate::decode::Decoder::new()
            .decl(o, Some(decl_name.clone()))
            .map_err(|e| e.to_string())
    };
    let wrong = move |e: String| whose.wrong(&e);
    crate::code::Code::read(sig, crate::code::PACK_ORIGIN, names, decl, wrong).map(Some)
}

/// An object of a pack: a reference read from its rows ([`Ref`]), viewed as the Lean object it
/// stands for.
#[derive(Clone, Copy)]
pub struct PackObj<'a> {
    pub src: &'a PackSrc,
    pub tt: &'a TermTables<'a>,
    pub values: &'a Values<'a>,
    pub r: Ref,
    /// The row of a value, read once for all that's asked of it: none where it can't be.
    row: Option<ValueView<'a>>,
}

fn bad<T>(m: impl Into<String>) -> Result<T> {
    Err(DecodeError(m.into()))
}

impl<'a> PackObj<'a> {
    #[inline]
    pub fn new(
        src: &'a PackSrc,
        tt: &'a TermTables<'a>,
        values: &'a Values<'a>,
        r: Ref,
    ) -> PackObj<'a> {
        let row = match r {
            Ref::Value(id) => values.get(id).ok(),
            _ => None,
        };
        PackObj {
            src,
            tt,
            values,
            r,
            row,
        }
    }

    /// What `r` is in the same pack.
    #[inline]
    pub fn with(self, r: Ref) -> PackObj<'a> {
        PackObj::new(self.src, self.tt, self.values, r)
    }

    fn name(self, id: u32) -> Result<NameView> {
        self.tt.name(id).map_err(|e| DecodeError(e.to_string()))
    }

    /// The row of the value `id`, which this is.
    #[inline]
    fn value(self, id: u32) -> Result<ValueView<'a>> {
        match self.row {
            Some(row) => Ok(row),
            None => self.values.get(id).map_err(|e| DecodeError(e.to_string())),
        }
    }

    /// `Name.hash` of the name object this is.
    pub fn name_obj_hash(self) -> Result<u64> {
        match self.r {
            Ref::Name(id) => self
                .tt
                .name_hash(id)
                .map_err(|e| DecodeError(e.to_string())),
            Ref::Scalar(0) => Ok(slean_base::names::ANONYMOUS_HASH),
            _ => bad("expected a name"),
        }
    }
}

impl View for PackObj<'_> {
    fn is_scalar(self) -> bool {
        match self.r {
            Ref::Scalar(_) => true,
            Ref::Name(id) => matches!(self.name(id), Ok(NameView::Anonymous)),
            _ => false,
        }
    }
    fn unbox(self) -> usize {
        match self.r {
            Ref::Scalar(v) => v as usize,
            _ => 0,
        }
    }
    fn keeper<'k>(self) -> Keeper<'k>
    where
        Self: 'k,
    {
        let Ref::Name(row) = self.r else {
            return Keeper::Nothing;
        };
        let row = row as usize;
        let all =
            std::iter::repeat_with(OnceLock::new).take(self.tt.n_names.div_ceil(4096) as usize);
        let names = self.src.names.get_or_init(|| all.collect());
        let Some(many) = names.get(row / 4096) else {
            return Keeper::Nothing;
        };
        let many = many.get_or_init(|| Box::new([const { OnceLock::new() }; 256]));
        Keeper::Place(&many[row / 16 % 256].get_or_init(Default::default)[row % 16])
    }
    fn tag(self) -> Result<u8> {
        match self.r {
            Ref::Value(i) => {
                let v = self.value(i)?;
                Ok(match v.kind {
                    value_kind::CTOR => v.tag,
                    value_kind::ARRAY => abi::LeanArray,
                    value_kind::SARRAY => abi::LeanScalarArray,
                    value_kind::THUNK => abi::LeanThunk,
                    value_kind::NAT => abi::LeanMPZ,
                    k => return bad(format!("value row {i} of kind {k}")),
                })
            }
            Ref::Name(id) => match self.name(id)? {
                NameView::Str(..) => Ok(1),
                NameView::Num(..) => Ok(2),
                NameView::Anonymous => bad("expected a heap object, found a scalar"),
            },
            Ref::Str(_) => Ok(abi::LeanString),
            Ref::Nat(_) => Ok(abi::LeanMPZ),
            Ref::Scalar(_) => bad("expected a heap object, found a scalar"),
            Ref::Level(_) | Ref::Expr(_) => bad("a level or expression in IR"),
        }
    }
    fn num_objs(self) -> Result<usize> {
        match self.r {
            Ref::Value(i) => {
                let v = self.value(i)?;
                if v.kind != value_kind::CTOR {
                    return bad(format!(
                        "expected a constructor object, found kind {}",
                        v.kind
                    ));
                }
                Ok(v.len())
            }
            Ref::Name(_) if !self.is_scalar() => Ok(2),
            _ => bad("expected a constructor object"),
        }
    }
    fn field(self, i: usize) -> Result<Self> {
        match self.r {
            Ref::Value(id) => {
                let v = self.value(id)?;
                if v.kind != value_kind::CTOR {
                    return bad("expected a constructor object");
                }
                Ok(self.with(v.field(i).map_err(|e| DecodeError(e.to_string()))?))
            }
            Ref::Name(id) => match (self.name(id)?, i) {
                (NameView::Str(p, _) | NameView::Num(p, _), 0) => Ok(self.with(Ref::Name(p.0))),
                (NameView::Str(_, s), 1) => Ok(self.with(Ref::Str(s.0))),
                (NameView::Num(_, NameNumber::Small(k)), 1) => Ok(self.with(Ref::Scalar(k))),
                // (a longer number has no row of its own: [`View::with_last_part`])
                _ => bad(format!("field {i} of a name")),
            },
            _ => bad("expected a constructor object"),
        }
    }
    fn ctor_u8(self, offset: usize) -> Result<u8> {
        let Ref::Value(id) = self.r else {
            return bad("expected a constructor object");
        };
        let v = self.value(id)?;
        let objs = 8 * v.len();
        if offset < objs {
            return bad("scalar offset inside the object fields");
        }
        v.scalars
            .get(offset - objs)
            .copied()
            .ok_or_else(|| DecodeError("scalar offset past the object".into()))
    }
    fn with_str<R>(self, f: impl FnOnce(&str) -> R) -> Result<R> {
        match self.r {
            Ref::Str(id) => (self.tt.str(id).map(f)).map_err(|e| DecodeError(e.to_string())),
            _ => bad("expected a string object"),
        }
    }
    fn with_last_part<R>(self, f: impl FnOnce(Part<'_>) -> R) -> Result<R> {
        let Ref::Name(id) = self.r else {
            return last_part_by_fields(self, f);
        };
        let text = |s: slean_term::StrId| self.tt.str(s.0).map_err(|e| DecodeError(e.to_string()));
        Ok(f(match self.name(id)? {
            NameView::Str(_, s) => Part::Str(text(s)?),
            NameView::Num(_, NameNumber::Small(n)) => Part::Num(n),
            NameView::Num(_, NameNumber::Big(digits)) => Part::Big(text(digits)?),
            NameView::Anonymous => return bad("the anonymous name has no parts"),
        }))
    }
    fn number(self) -> Result<(bool, Vec<u64>)> {
        let Ref::Nat(id) = self.r else {
            return bad("expected a big number object");
        };
        let v = self.value(id)?;
        let limb = |c: &[u8]| {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            u64::from_le_bytes(b)
        };
        Ok((v.tag != 0, v.scalars.chunks(8).map(limb).collect()))
    }
    /// (A row's hash is the one that its parts make. One that isn't is no name to a pack, and an object of its own there.)
    fn name_hash(self) -> Result<Option<u64>> {
        let Ref::Value(id) = self.r else {
            return Ok(None);
        };
        let hash = self.value(id)?.scalars.first_chunk();
        Ok(hash.map(|b| u64::from_le_bytes(*b)))
    }
    fn array(self) -> Result<Vec<Self>> {
        let Ref::Value(id) = self.r else {
            return bad("expected an array object");
        };
        let v = self.value(id)?;
        if v.kind != value_kind::ARRAY {
            return bad("expected an array object");
        }
        v.fields()
            .map(|f| {
                f.map(|r| self.with(r))
                    .map_err(|e| DecodeError(e.to_string()))
            })
            .collect()
    }
}
