//! spec 017 FR54: a pack's rows read as Lean objects by the IR's decoder ([`View`]), so that an
//! interpreter environment ([`crate::fileenv::FileEnv`]) reads the IR and the attributes of the
//! modules a pack holds from the pack itself, no `.olean` bytes made: a package pack of a
//! search-path directory (a release's `lib/lean/core.slean`, the CDN's `cdn.package.slean`) or a
//! module's own pack (`lean -o M.slean` under the pack writer).

use slean_base::name;
use slean_base::number::Natural;
use slean_base::serial::Serial;
use slean_base::sync::OnceLock;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use slean_pack::adapter::PartInfo;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::{Pack, Values};
use slean_pack::terms::TermTables;
use slean_term::{NameNumber, NameView};

use crate::abi;
use crate::code::Slots;
use crate::decode::{DecodeError, Keeper, Result, View, last_part_by_fields};
use crate::name::{Comp, Name};
use crate::types::Constructor;

/// A pack as the IR reads it, shared by the modules read from it.
pub struct PackSrc {
    pub path: PathBuf,
    pack: Arc<Pack>,
    /// Its part rows.
    parts: Vec<PartInfo>,
    serial: Serial,
    /// The names decoded from it, by their rows: each once for all the declarations read from it (spec 015 FR64), and
    /// gone with it, as a build may open a pack again and again.
    names: OnceLock<Slots<SixteenNames, 256>>,
    /// What [`PackSrc::views`] gives, once asked for: slices of the bytes that `pack` holds.
    views: OnceLock<std::result::Result<Views<'static>, String>>,
}

/// The names of sixteen rows of a pack: Lean's has 2.4 million, of which a run reads a few thousand, here and there.
type SixteenNames = OnceLock<Box<[OnceLock<Name>; 16]>>;

/// The term tables and the value table of a pack.
type Views<'a> = (TermTables<'a>, Values<'a>);

impl PackSrc {
    /// The pack at `path` (`slean_pack::install::open`), its parts read once a process while it is used,
    /// those of the 8 packs used last kept, read outside the lock of the packs (spec 015 FR55: a module loaded from a
    /// pack opens it, and fifty Lake threads waited fifteen minutes behind its parts read again
    /// under that lock, for every module of a Mathlib build).
    pub fn open(path: &Path) -> std::result::Result<Arc<PackSrc>, String> {
        static PACKS: slean_base::open_cache::OpenCache<PathBuf, usize, PackSrc> =
            slean_base::open_cache::OpenCache::new(8);
        let pack = slean_pack::install::open(path).map_err(|e| e.to_string())?;
        // (what is kept holds its pack: while it lives, no other pack is at that address)
        let at = Arc::as_ptr(&pack) as usize;
        PACKS.get_or_open(path.to_path_buf(), at, || {
            let parts = slean_pack::adapter::part_infos(&pack);
            Ok(PackSrc {
                path: path.to_path_buf(),
                parts: parts.map_err(|e| format!("{}: {e}", path.display()))?,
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

    /// Which pack is mapped (`slean_pack::raw::Pack::key`).
    pub fn pack_key(&self) -> slean_pack::raw::Key {
        self.pack.key()
    }

    /// Its term tables and value table, for [`PackObj`]s.
    pub fn views(&self) -> std::result::Result<&Views<'_>, String> {
        let views = self.views.get_or_init(|| {
            let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
            // SAFETY: the views are slices of the file's bytes, which `pack` keeps mapped where they are for as long as
            // `self` lives; they are given out for no longer than a borrow of `self`.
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
    pub fn module_row(&self, m: &Name) -> Option<u32> {
        let modules = self.pack.modules().ok()?;
        if self.pack.profile == slean_pack::format::Profile::Module as u8 {
            return (modules.len() == 1).then_some(0);
        }
        slean_pack::held::row_of(&self.pack, &crate::fileenv::parts_of(m))
    }

    /// The name of its module `row`.
    pub fn module_name(&self, row: u32) -> Option<Name> {
        let id = self.pack.modules().ok()?.get(row).ok()?.name;
        name_at(&self.views().ok()?.0, id).ok()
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
    pub fn ir_row(&self, f: &Name) -> Option<u32> {
        let (tt, values) = self.views().ok()?;
        let index = slean_pack::index::IrIndex::of(&self.pack).ok()?;
        index.decls(f.lean_hash()).find(|&row| {
            matches!(values.get(row).and_then(|d| d.field(0)),
                Ok(Ref::Name(n)) if name_is(tt, n, f).unwrap_or(false))
        })
    }

    /// The row of a module of a package pack that has the constant `f` (found through its INDEX by the
    /// name's hash).
    pub fn module_of(&self, f: &Name) -> std::result::Result<Option<u32>, String> {
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let (tt, _) = self.views()?;
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let index = slean_pack::index::Index::of(&self.pack).map_err(|x| e(&x))?;
        for row in index.consts(f.lean_hash()) {
            let c = consts.get(row).map_err(|x| e(&x))?;
            if name_is(tt, c.name, f)? {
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
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, _) = self.views()?;
        let name = |i| name_at(tt, consts.get(i).map_err(|x| e(&x))?.name).map_err(|x| e(&x));
        (part.consts.0..part.consts.1).map(name).collect()
    }

    /// spec 015 FR40: the constructors named `c` that a package pack holds, each by the row of its module and what it is
    /// (found through its INDEX by the names' hashes); none for a pack without an index.
    pub fn constructors_named(
        &self,
        c: &Name,
    ) -> std::result::Result<Option<Vec<(u32, Constructor)>>, String> {
        let Ok(index) = slean_pack::index::Index::of(&self.pack) else {
            return Ok(None);
        };
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, values) = self.views()?;
        let mut found = Vec::new();
        for row in index.consts(c.lean_hash()) {
            let k = consts.get(row).map_err(|x| e(&x))?;
            if k.kind != slean_pack::format::const_kind::CTOR || !name_is(tt, k.name, c)? {
                continue;
            }
            // (its `extra` row: its type, which the same module declares, …)
            let ty = match values.get(k.extra).and_then(|x| x.field(0)) {
                Ok(Ref::Name(ty)) => name_at(tt, ty).map_err(|x| e(&x))?,
                Ok(r) => return Err(e(&format!("a constructor's type {r:?}"))),
                Err(x) => return Err(e(&x)),
            };
            for row in index.consts(ty.lean_hash()) {
                let t = consts.get(row).map_err(|x| e(&x))?;
                if t.module == k.module && name_is(tt, t.name, &ty)? {
                    let all = self.constructors_of(&t)?;
                    let is = |(name, is)| Some((k.module, is)).filter(|_| name == *c);
                    found.extend(all.into_iter().filter_map(is));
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
        let consts = consts.map_err(|e| format!("{}: {e}", self.path.display()))?;
        let mut all = Vec::new();
        for i in part.consts.0..part.consts.1 {
            let c = consts.get(i);
            let c = c.map_err(|e| format!("{}: {e}", self.path.display()))?;
            all.extend(self.constructors_of(&c)?);
        }
        Ok(all)
    }

    /// The constructors of the constant `c`; none if it isn't an inductive type.
    fn constructors_of(
        &self,
        c: &slean_pack::format::ConstRow,
    ) -> std::result::Result<Vec<(Name, Constructor)>, String> {
        if c.kind != slean_pack::format::const_kind::INDUCT {
            return Ok(Vec::new());
        }
        let wrong = |what: &dyn std::fmt::Display| format!("{}: {what}", self.path.display());
        let (tt, values) = self.views()?;
        // (its `extra` row: the types declared with it, its constructors, …)
        let ctors = match values.get(c.extra).and_then(|x| x.field(1)) {
            Ok(Ref::Value(ctors)) => values.get(ctors),
            Ok(r) => return Err(wrong(&format!("constructors {r:?}"))),
            Err(e) => Err(e),
        };
        let ctors = ctors.map_err(|e| wrong(&e))?;
        let name = |i| match ctors.field(i) {
            Ok(Ref::Name(c)) => name_at(tt, c).map_err(|e| wrong(&e)),
            Ok(r) => Err(wrong(&format!("a constructor {r:?}"))),
            Err(e) => Err(wrong(&e)),
        };
        let names = (0..ctors.len()).map(name);
        Ok(Constructor::number(
            names.collect::<std::result::Result<_, _>>()?,
        ))
    }

    /// Whether module `row`'s `main` (a constant of its first data part) returns `IO UInt32`, as
    /// `interp::type_returns_uint32` reads a `.olean`'s: its type, past one arrow, applied to
    /// `UInt32`; `None` when it has no `main`.
    pub fn main_returns_uint32(&self, row: u32) -> std::result::Result<Option<bool>, String> {
        use slean_term::ExprView;
        let Some(part) = self.olean_part(row) else {
            return Ok(None);
        };
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let (tt, _) = self.views()?;
        let main = Name::from(name!("main"));
        for i in part.consts.0..part.consts.1 {
            let c = consts.get(i).map_err(|x| e(&x))?;
            if !name_is(tt, c.name, &main)? {
                continue;
            }
            let mut ty = tt.expr(c.ty).map_err(|x| e(&x))?;
            if let ExprView::Pi(_, _, body, _) = ty {
                ty = tt.expr(body.0).map_err(|x| e(&x))?;
            }
            if let ExprView::App(_, arg) = ty
                && let ExprView::Const(n, _) = tt.expr(arg.0).map_err(|x| e(&x))?
            {
                return name_is(tt, n.0, &Name::from(name!("UInt32"))).map(Some);
            }
            return Ok(Some(false));
        }
        Ok(None)
    }
}

/// The pack's name `id`.
pub(crate) fn name_at(
    tt: &TermTables<'_>,
    mut id: u32,
) -> std::result::Result<Name, slean_pack::raw::Error> {
    let mut comps = Vec::new();
    while let Some((prefix, part)) = last_part(tt, id)? {
        comps.push(part);
        id = prefix;
    }
    comps.reverse();
    Ok(Name::from_comps(comps))
}

/// The last part of the pack's name `id`, and the name before it: none for the empty one.
fn last_part(
    tt: &TermTables<'_>,
    id: u32,
) -> std::result::Result<Option<(u32, Comp)>, slean_pack::raw::Error> {
    Ok(match tt.name(id)?.view() {
        NameView::Anonymous => None,
        NameView::Str(p, s) => Some((p.0, Comp::Str(tt.str(s.0)?.into()))),
        NameView::Num(p, NameNumber::Small(n)) => Some((p.0, Comp::Num(n))),
        NameView::Num(p, NameNumber::Big(digits)) => {
            Some((p.0, Comp::of(long_number(tt.str(digits.0)?)?)))
        }
    })
}

/// The number with these digits, one of 2^64 or more of a pack's name.
fn long_number(digits: &str) -> std::result::Result<Natural, slean_pack::raw::Error> {
    Natural::from_decimal(digits.as_bytes())
        .ok_or_else(|| slean_pack::raw::Error::Header(format!("a name's number {digits:?}")))
}

/// Whether the pack's name `id` is `m`, compared component by component from the last.
pub(crate) fn name_is(
    tt: &TermTables<'_>,
    mut id: u32,
    m: &Name,
) -> std::result::Result<bool, String> {
    for c in m.comps().iter().rev() {
        let n = tt.name(id).map_err(|e| e.to_string())?;
        let same = match (n.view(), c) {
            (NameView::Str(p, s), Comp::Str(want)) => {
                id = p.0;
                tt.str(s.0).map_err(|e| e.to_string())? == &**want
            }
            (NameView::Num(p, NameNumber::Small(k)), Comp::Num(want)) => {
                id = p.0;
                k == *want
            }
            (NameView::Num(p, NameNumber::Big(digits)), Comp::Long(want)) => {
                id = p.0;
                let digits = tt.str(digits.0).map_err(|e| e.to_string())?;
                long_number(digits).map_err(|e| e.to_string())? == **want
            }
            _ => false,
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(matches!(
        tt.name(id).map_err(|e| e.to_string())?.view(),
        NameView::Anonymous
    ))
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
/// functions the names in its body are.
pub fn pack_decl_code(
    src: &Arc<PackSrc>,
    d: u32,
    name: Name,
    names: crate::code::Meaning<'_>,
) -> std::result::Result<Option<crate::code::Code>, String> {
    let (tt, values) = src.views()?;
    let named = matches!(values.get(d).and_then(|v| v.field(0)),
        Ok(Ref::Name(n)) if name_is(tt, n, &name)?);
    if !named {
        return Ok(None);
    }
    let o = PackObj {
        src,
        tt,
        values,
        r: Ref::Value(d),
    };
    let sig = crate::decode::Decoder::new()
        .decl_signature(o, Some(name))
        .map_err(|e| e.to_string())?;
    let held = src.clone();
    let decl_name = sig.name.clone();
    let decl = move || {
        let (tt, values) = held.views()?;
        let o = PackObj {
            src: &held,
            tt,
            values,
            r: Ref::Value(d),
        };
        crate::decode::Decoder::new()
            .decl(o, Some(decl_name.clone()))
            .map_err(|e| e.to_string())
    };
    crate::code::Code::read(sig, crate::code::PACK_ORIGIN, names, decl).map(Some)
}

/// An object of a pack: a reference read from its rows ([`Ref`]), viewed as the Lean object it
/// stands for.
#[derive(Clone, Copy)]
pub struct PackObj<'a> {
    pub src: &'a PackSrc,
    pub tt: &'a TermTables<'a>,
    pub values: &'a Values<'a>,
    pub r: Ref,
}

fn bad<T>(m: impl Into<String>) -> Result<T> {
    Err(DecodeError(m.into()))
}

impl<'a> PackObj<'a> {
    fn with(self, r: Ref) -> PackObj<'a> {
        PackObj { r, ..self }
    }

    fn name(self, id: u32) -> Result<NameView> {
        Ok(self
            .tt
            .name(id)
            .map_err(|e| DecodeError(e.to_string()))?
            .view())
    }

    fn value(self, id: u32) -> Result<slean_pack::raw::ValueView<'a>> {
        self.values.get(id).map_err(|e| DecodeError(e.to_string()))
    }

    /// `Name.hash` of the name object this is (1723 for `anonymous`).
    pub fn name_obj_hash(self) -> Result<u64> {
        match self.r {
            Ref::Name(id) => Ok(self
                .tt
                .name(id)
                .map_err(|e| DecodeError(e.to_string()))?
                .hash()),
            Ref::Scalar(0) => Ok(1723),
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
        let rows = self.tt.n_names.div_ceil(16) as usize;
        let names = self.src.names.get_or_init(|| Slots::below(rows));
        let Some(sixteen) = names.slot(row / 16) else {
            return Keeper::Nothing;
        };
        Keeper::Place(&sixteen.get_or_init(Default::default)[row as usize % 16])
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
    fn string(self) -> Result<String> {
        match self.r {
            Ref::Str(id) => Ok(self
                .tt
                .str(id)
                .map_err(|e| DecodeError(e.to_string()))?
                .to_owned()),
            _ => bad("expected a string object"),
        }
    }
    fn str_eq(self, s: &str) -> bool {
        matches!(self.r, Ref::Str(id) if self.tt.str(id).is_ok_and(|x| x == s))
    }
    fn mpz_limbs(self) -> Result<Vec<u64>> {
        let Ref::Nat(id) = self.r else {
            return bad("expected a big number object");
        };
        let v = self.value(id)?;
        Ok(v.scalars
            .chunks(8)
            .map(|c| {
                let mut b = [0u8; 8];
                b[..c.len()].copy_from_slice(c);
                u64::from_le_bytes(b)
            })
            .collect())
    }
    /// (In the table of the pack's names a number of 2^64 or more is its digits, which are no object.)
    fn last_part(self) -> Result<Comp> {
        let Ref::Name(id) = self.r else {
            return last_part_by_fields(self);
        };
        let part = last_part(self.tt, id).map_err(|e| DecodeError(e.to_string()))?;
        let part = part.map(|(_, part)| part);
        part.ok_or_else(|| DecodeError("the empty name has no part".into()))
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
