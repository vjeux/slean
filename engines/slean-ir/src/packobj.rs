//! spec 017 FR54: a pack's rows read as Lean objects by the IR's decoder ([`View`]), so that an
//! interpreter environment ([`crate::fileenv::FileEnv`]) reads the IR and the attributes of the
//! modules a pack holds from the pack itself, no `.olean` bytes made: a package pack of a
//! search-path directory (a release's `lib/lean/core.slean`, a package's
//! `<pkg>.package.slean`) or a module's own pack (`lean -o M.slean` under the pack writer).

use std::path::{Path, PathBuf};
use std::sync::Arc;

use slean_pack::adapter::PartInfo;
use slean_pack::format::{Ref, value_kind};
use slean_pack::raw::{Pack, Values};
use slean_pack::terms::TermTables;
use slean_term::NameView;

use crate::abi;
use crate::decode::{DecodeError, Result, View};
use crate::name::Name;

/// A pack mapped for the IR's reads, shared by the modules read from it.
pub struct PackSrc {
    pub path: PathBuf,
    pack: Pack,
    /// Its part rows, each module's together, in the modules' order.
    parts: Vec<PartInfo>,
    /// What tells its objects apart from every other source's in a decoder's caches by address.
    key: usize,
    /// spec 047 FR1: the constant rows by their names' hashes, for a pack without an INDEX (a
    /// module pack), made once a declaration's facts are asked for.
    const_hashes: slean_base::sync::OnceLock<crate::code::FxMap<u64, Vec<u32>>>,
}

/// A mapped pack file, as the pack's bytes.
struct Mapped(slean_olean::archive::ReadOnlyMap);

impl AsRef<[u8]> for Mapped {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl PackSrc {
    /// The pack at `path` (its raw copy when it is compact: a release's `core.slean`,
    /// `slean_pack::install::raw_path`), mapped and its parts read once a process while it is used,
    /// the 8 packs used last kept (by its path and its file's identity: a pack replaced since is
    /// mapped again), opened outside the lock of the packs (spec 015 FR55: a module loaded from a
    /// pack opens it, and fifty Lake threads waited fifteen minutes behind its parts read again
    /// under that lock, for every module of a Mathlib build).
    pub fn open(path: &Path) -> std::result::Result<Arc<PackSrc>, String> {
        type Id = (u64, u64, u64, std::time::SystemTime);
        static PACKS: crate::open_cache::OpenCache<PathBuf, Id, PackSrc> =
            crate::open_cache::OpenCache::new(8);
        static KEYS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", path.display());
        let raw = slean_pack::install::raw_path(path).map_err(|x| e(&x))?;
        let open = || -> std::result::Result<PackSrc, String> {
            let map =
                slean_olean::archive::map_readonly(&raw).ok_or_else(|| e(&"cannot be mapped"))?;
            let bytes: slean_pack::raw::Backing = Arc::new(Mapped(map));
            let pack = Pack::open(bytes).map_err(|x| e(&x))?;
            let mut parts = slean_pack::adapter::part_infos(&pack).map_err(|x| e(&x))?;
            parts.sort_by_key(|p| p.module);
            Ok(PackSrc {
                path: path.to_path_buf(),
                pack,
                parts,
                key: KEYS.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
                const_hashes: Default::default(),
            })
        };
        match crate::fileenv::file_id(&raw) {
            Some(id) => PACKS.get_or_open(path.to_path_buf(), id, open),
            None => open().map(Arc::new),
        }
    }

    /// What tells this pack's objects apart from every other source's (a pack opened again has
    /// another).
    pub fn key(&self) -> usize {
        self.key
    }

    /// The content id of the pack mapped (`slean_pack::raw::Pack::content_id`).
    pub fn content_id(&self) -> [u8; 32] {
        self.pack.content_id
    }

    /// Its term tables and value table, for [`PackObj`]s.
    pub fn views(&self) -> std::result::Result<(TermTables<'_>, Values<'_>), String> {
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        Ok((
            TermTables::of(&self.pack).map_err(|x| e(&x))?,
            self.pack.values().map_err(|x| e(&x))?,
        ))
    }

    /// The row of module `m` in this pack: a module pack's one module, or a package pack's
    /// module of that name (found through its INDEX by its name's hash).
    pub fn module_row(&self, m: &Name) -> Option<u32> {
        let modules = self.pack.modules().ok()?;
        if self.pack.profile == slean_pack::format::Profile::Module as u8 {
            return (modules.len() == 1).then_some(0);
        }
        let tt = TermTables::of(&self.pack).ok()?;
        let index = slean_pack::index::Index::of(&self.pack).ok()?;
        index.modules(m.lean_hash()).find(|&row| {
            modules
                .get(row)
                .is_ok_and(|r| name_is(&tt, r.name, m).unwrap_or(false))
        })
    }

    /// How many modules it holds.
    pub fn module_count(&self) -> u32 {
        self.pack.modules().map_or(0, |m| m.len())
    }

    /// The parts of module `row`.
    fn parts_of(&self, row: u32) -> &[PartInfo] {
        let from = self.parts.partition_point(|p| p.module < row);
        let n = self.parts[from..].partition_point(|p| p.module == row);
        &self.parts[from..from + n]
    }

    /// spec 015 FR74: the value row of the IR declaration `f` of a package pack, with its body,
    /// whichever of the pack's modules declares it and whoever sees it (found through the pack's
    /// IRINDEX by the name's hash).
    pub fn ir_row(&self, f: &Name) -> Option<u32> {
        let (tt, values) = self.views().ok()?;
        let index = slean_pack::index::IrIndex::of(&self.pack).ok()?;
        index.decls(f.lean_hash()).find(|&row| {
            matches!(values.get(row).and_then(|d| d.field(0)),
                Ok(Ref::Name(n)) if name_is(&tt, n, f).unwrap_or(false))
        })
    }

    /// The part of module `row` that holds its IR: its last IR part (a module of the module
    /// system's `.ir`), else its first data part (a module outside it keeps its IR in its
    /// `.olean`).
    pub fn ir_part(&self, row: u32) -> Option<&PartInfo> {
        let mine = || self.parts_of(row).iter();
        mine()
            .filter(|p| p.level >= 3)
            .max_by_key(|p| p.level)
            .or_else(|| mine().filter(|p| p.level < 3).min_by_key(|p| p.level))
    }

    /// Whether `f` is a constant of `part`, and whether it is one of the names listed beside them.
    pub fn names(&self, part: &PartInfo, f: &Name) -> std::result::Result<(bool, bool), String> {
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let mut constant = false;
        for row in self.const_rows(f, &tt, &consts) {
            let c = consts.get(row).map_err(|x| e(&x))?;
            constant |= (part.consts.0..part.consts.1).contains(&row) && name_is(&tt, c.name, f)?;
        }
        let lists = self.pack.lists().map_err(|x| e(&x))?;
        let mut other = false;
        for n in lists.get(part.extra).map_err(|x| e(&x))? {
            other |= name_is(&tt, n, f)?;
        }
        Ok((constant, other))
    }

    /// spec 047 FR1: the facts the kernel type of the constant `f` gives its IR declaration of
    /// `arity` parameters (found through the pack's INDEX by its name's hash): that of the module
    /// `row`, or of whichever has it.
    pub fn kernel_facts(
        &self,
        f: &Name,
        arity: usize,
        row: Option<u32>,
    ) -> std::result::Result<Option<crate::facts::DeclFacts>, String> {
        let r = self.with_constant(f, row, |tt, c| {
            crate::facts::decl_facts(&mut PackExprs(tt), f, c.ty, arity)
        })?;
        Ok(r.flatten())
    }

    /// The row of a module that has the constant `f`.
    pub fn module_of(&self, f: &Name) -> std::result::Result<Option<u32>, String> {
        self.with_constant(f, None, |_, c| Ok(c.module))
    }

    /// `k` of the constant row `f` of the module `module`, or of whichever has one; `None` without one.
    fn with_constant<T>(
        &self,
        f: &Name,
        module: Option<u32>,
        k: impl FnOnce(&TermTables<'_>, &slean_pack::format::ConstRow) -> Result<T>,
    ) -> std::result::Result<Option<T>, String> {
        let e = |m: &dyn std::fmt::Display| format!("{}: {m}", self.path.display());
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let consts = self.pack.consts().map_err(|x| e(&x))?;
        let of_module = |row: u32| {
            let parts = module.map(|m| self.parts_of(m));
            parts.is_none_or(|p| p.iter().any(|p| (p.consts.0..p.consts.1).contains(&row)))
        };
        for row in self.const_rows(f, &tt, &consts) {
            let c = consts.get(row).map_err(|x| e(&x))?;
            if of_module(row) && name_is(&tt, c.name, f)? {
                return k(&tt, &c).map(Some).map_err(|x| e(&x.0));
            }
        }
        Ok(None)
    }

    /// The constant rows whose names have `f`'s hash: through a package pack's INDEX, else a
    /// module pack's rows indexed by their names' hashes once.
    fn const_rows(
        &self,
        f: &Name,
        tt: &TermTables<'_>,
        consts: &slean_pack::raw::Consts<'_>,
    ) -> Vec<u32> {
        let h = f.lean_hash();
        match slean_pack::index::Index::of(&self.pack) {
            Ok(index) => index.consts(h).collect(),
            Err(_) => {
                let by_hash = self.const_hashes.get_or_init(|| {
                    let mut m: crate::code::FxMap<u64, Vec<u32>> = Default::default();
                    for row in 0..consts.len() {
                        if let Ok(c) = consts.get(row)
                            && let Ok(n) = tt.name(c.name)
                        {
                            m.entry(n.hash()).or_default().push(row);
                        }
                    }
                    m
                });
                by_hash.get(&h).cloned().unwrap_or_default()
            }
        }
    }

    /// The first data part of module `row`: its `.olean`'s, where its attributes are.
    pub fn olean_part(&self, row: u32) -> Option<&PartInfo> {
        self.parts_of(row)
            .iter()
            .filter(|p| p.level < 3)
            .min_by_key(|p| p.level)
    }

    /// The last data part of module `row`: with all its extensions' entries, those a module of the
    /// module system does not export too.
    pub fn whole_part(&self, row: u32) -> Option<&PartInfo> {
        self.parts_of(row)
            .iter()
            .filter(|p| p.level < 3)
            .max_by_key(|p| p.level)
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
        let tt = TermTables::of(&self.pack).map_err(|x| e(&x))?;
        let main = Name::from_dotted("main");
        for i in part.consts.0..part.consts.1 {
            let c = consts.get(i).map_err(|x| e(&x))?;
            if !name_is(&tt, c.name, &main)? {
                continue;
            }
            let mut ty = tt.expr(c.ty).map_err(|x| e(&x))?;
            if let ExprView::Pi(_, _, body, _) = ty {
                ty = tt.expr(body.0).map_err(|x| e(&x))?;
            }
            if let ExprView::App(_, arg) = ty
                && let ExprView::Const(n, _) = tt.expr(arg.0).map_err(|x| e(&x))?
            {
                return name_is(&tt, n.0, &Name::from_dotted("UInt32")).map(Some);
            }
            return Ok(Some(false));
        }
        Ok(None)
    }
}

/// spec 047 FR1: a pack's kernel expressions, by their rows in its term table.
struct PackExprs<'a, 'b>(&'b TermTables<'a>);

impl PackExprs<'_, '_> {
    /// The dotted name of the pack's name `id`.
    fn dotted(&self, mut id: u32) -> Result<String> {
        let mut comps = Vec::new();
        loop {
            match self
                .0
                .name(id)
                .map_err(|x| DecodeError(x.to_string()))?
                .view()
            {
                NameView::Anonymous => break,
                NameView::Str(p, s) => {
                    comps.push(
                        self.0
                            .str(s.0)
                            .map_err(|x| DecodeError(x.to_string()))?
                            .to_string(),
                    );
                    id = p.0;
                }
                NameView::Num(p, k) => {
                    comps.push(k.to_string());
                    id = p.0;
                }
            }
        }
        comps.reverse();
        Ok(comps.join("."))
    }
}

impl crate::facts::Exprs for PackExprs<'_, '_> {
    type E = u32;
    fn node(&mut self, e: u32) -> Result<crate::facts::Node<u32>> {
        use crate::facts::Node;
        use slean_term::ExprView;
        let v = self.0.expr(e).map_err(|x| DecodeError(x.to_string()))?;
        Ok(match v {
            ExprView::BVar(i) => Node::BVar(i as u64),
            ExprView::Const(n, _) => Node::Const(self.dotted(n.0)?),
            ExprView::App(f, a) => Node::App(f.0, a.0),
            ExprView::Lam(_, ty, b, _) => Node::Lam(ty.0, b.0),
            ExprView::Pi(_, ty, b, bi) => {
                Node::Pi(ty.0, b.0, bi == slean_term::BinderInfo::InstImplicit)
            }
            ExprView::NatSmall(n) => Node::Nat(Some(n as u128)),
            ExprView::NatBig(k) => {
                let n = self.0.nat(k.0).map_err(|x| DecodeError(x.to_string()))?;
                Node::Nat(u128::try_from(n).ok())
            }
            ExprView::MData(_, b) => Node::MData(b.0),
            ExprView::Sort(_) => Node::Sort,
            _ => Node::Other,
        })
    }
}

/// Whether the pack's name `id` is `m`, compared component by component from the last.
fn name_is(tt: &TermTables<'_>, mut id: u32, m: &Name) -> std::result::Result<bool, String> {
    use crate::name::Comp;
    for c in m.comps().iter().rev() {
        let n = tt.name(id).map_err(|e| e.to_string())?;
        let same = match (n.view(), c) {
            (NameView::Str(p, s), Comp::Str(want)) => {
                id = p.0;
                tt.str(s.0).map_err(|e| e.to_string())? == &**want
            }
            (NameView::Num(p, k), Comp::Num(want)) => {
                id = p.0;
                k == *want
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

/// spec 015 FR64: the code of the pack's IR declaration at value row `d`, named `name`: its
/// signature decoded now and its body when it first runs, from the pack itself (no Lean object
/// made; its origin [`crate::code::PACK_ORIGIN`]). `None` when the row is no declaration of that
/// name: the row an import found need not hold it in a pack written at the path since. `scope`: whose
/// functions the names in its body are ([`crate::code::Code::scope`]).
pub fn pack_decl_code(
    src: &Arc<PackSrc>,
    d: u32,
    name: Name,
    scope: crate::code::Scope,
) -> std::result::Result<Option<crate::code::Code>, String> {
    let (tt, values) = src.views()?;
    let named = matches!(values.get(d).and_then(|v| v.field(0)),
        Ok(Ref::Name(n)) if name_is(&tt, n, &name)?);
    if !named {
        return Ok(None);
    }
    let o = PackObj {
        src,
        tt: &tt,
        values: &values,
        r: Ref::Value(d),
    };
    let sig = crate::decode::Decoder::new()
        .decl_signature(o, Some(name))
        .map_err(|e| e.to_string())?;
    let held = src.clone();
    let decl_name = sig.name.clone();
    let source: crate::code::BodySource = Box::new(move || {
        let (tt, values) = held.views()?;
        let o = PackObj {
            src: &held,
            tt: &tt,
            values: &values,
            r: Ref::Value(d),
        };
        let decl = crate::decode::Decoder::new()
            .decl(o, Some(decl_name.clone()))
            .map_err(|e| e.to_string())?;
        crate::code::compile_body(&decl, scope)
    });
    crate::code::Code::lazy(
        sig.name,
        &sig.params,
        &sig.ty,
        sig.sorry_dep,
        sig.is_extern,
        sig.body_is_unreachable,
        crate::code::PACK_ORIGIN,
        scope,
        source,
    )
    .map(Some)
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
    fn addr(self) -> usize {
        let (kind, id) = match self.r {
            Ref::Value(i) => (1, i as usize),
            Ref::Name(i) => (2, i as usize),
            Ref::Level(i) => (3, i as usize),
            Ref::Expr(i) => (4, i as usize),
            Ref::Str(i) => (5, i as usize),
            Ref::Nat(i) => (6, i as usize),
            Ref::Scalar(v) => (7, v as usize & 0xff_ffff_ffff),
        };
        // Above any address of the process or of a module file: a pack's objects and kinds
        // apart.
        (1 << 63) | (self.src.key << 44) | (kind << 40) | id
    }
    fn tag(self) -> Result<u8> {
        match self.r {
            Ref::Value(i) => {
                let v = self.value(i)?;
                Ok(match v.kind {
                    value_kind::CTOR => v.tag,
                    value_kind::ARRAY => abi::LEAN_ARRAY,
                    value_kind::SARRAY => abi::LEAN_SCALAR_ARRAY,
                    value_kind::THUNK => abi::LEAN_THUNK,
                    value_kind::NAT => abi::LEAN_MPZ,
                    k => return bad(format!("value row {i} of kind {k}")),
                })
            }
            Ref::Name(id) => match self.name(id)? {
                NameView::Str(..) => Ok(1),
                NameView::Num(..) => Ok(2),
                NameView::Anonymous => bad("expected a heap object, found a scalar"),
            },
            Ref::Str(_) => Ok(abi::LEAN_STRING),
            Ref::Nat(_) => Ok(abi::LEAN_MPZ),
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
                (NameView::Num(_, k), 1) => Ok(self.with(Ref::Scalar(k))),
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
    /// spec 015 FR64: a pack's object is named by its address while the process lives (its pack's
    /// key is never reused), as a persistent object of the process is: its names are decoded once
    /// for every declaration, not once in each.
    fn persistent(self) -> bool {
        true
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
