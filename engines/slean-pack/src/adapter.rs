//! Lean's module files to a module pack, and back (spec 017 DEC-9's stock adapter).
//!
//! [`module_pack`] reads a module's part chains (`.olean`, `.olean.server`, `.olean.private`, then
//! `.ir.sig`, `.ir`) through slean-olean's bounds-checked image, and writes one pack:
//! - every constant as a typed row, its names, levels and expressions interned in the pack's
//!   term tables;
//! - everything else (imports, extension entries, IR) as generic value rows, children first and
//!   deduplicated, where an object is typed only when it provably is a term: a `Name` whose stored
//!   hash is the one Lean computes from its components, an `Expr` whose decoded term re-encodes
//!   to its exact scalar bytes (its `Expr.Data` and binder or `let` flag). Anything else stays
//!   generic, so nothing is guessed.
//!
//! [`module_files`] writes the files back from a pack: every object encoded from the pack's rows (slean-olean's
//! encoder, which reads each term's row where an object needs it, and computes every computed field) and
//! compacted as Lean's `saveModuleDataParts` does.

use crate::format::*;
use crate::held::Held;
use crate::raw::{Error as PackError, Pack};
use crate::tables::{DeclTables, ListTable, Most, ValueTable};
use crate::terms::TermTables;
use crate::write::{self, Section};
use slean_base::hash::table::FxHashMap;
use slean_base::names::{self, Name};
use slean_base::part::Part;
use slean_olean::decode::{ConstantInfo, Decoder};
use slean_olean::encode::{EncNode, Encoder, Hid, TermRows};
use slean_olean::image::{
    Image, Ptr, TAG_ARRAY, TAG_MPZ, TAG_PROMISE, TAG_REF, TAG_SCALAR_ARRAY, TAG_STRING, TAG_TASK,
    TAG_THUNK, check_child,
};
use slean_olean::module::ModuleData;
use slean_olean::term::TermsSink;
use slean_olean::writer::{Child, Compactor, Node, ObjGraph};
use slean_term::decl::{
    AxiomVal, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal,
    OpaqueVal, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints, TheoremVal,
};
use slean_term::{
    Builder, ExprId, ExprView, KVMap, LevelId, LevelView, LevelsId, MDataId, NameId, NameView,
    NatId, Store, StrId, SyntaxId, SyntaxNode, Terms, TermsMut,
};
use std::fmt;

/// Why a module's files could not become a pack, or a pack its files.
#[derive(Debug)]
pub enum Error {
    /// The module files are malformed (slean-olean's checks).
    Olean(slean_olean::error::Error),
    /// The pack is malformed.
    Pack(PackError),
    /// An object a pack cannot hold (a closure, an external object, a cell, a promise).
    Unstorable(String),
    /// A part's file could not be written: its path and why ([`for_each_module_file`]).
    Write(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Error::Olean(e) => write!(f, "{e}"),
            Error::Pack(e) => write!(f, "{e}"),
            Error::Unstorable(m) => write!(f, "cannot be stored in a pack: {m}"),
            Error::Write(m) => write!(f, "{m}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<slean_olean::error::Error> for Error {
    fn from(e: slean_olean::error::Error) -> Error {
        Error::Olean(e)
    }
}

impl From<PackError> for Error {
    fn from(e: PackError) -> Error {
        Error::Pack(e)
    }
}

type Result<T> = std::result::Result<T, Error>;

/// One part file: its header, kept so that [`module_files`] writes it back as it was, and its
/// `ModuleData`'s rows.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartInfo {
    pub level: u8,
    pub version: u8,
    pub flags: u8,
    pub base_addr: u64,
    pub lean_version: String,
    pub githash: String,
    pub is_module: bool,
    /// The value row of its `imports` array.
    pub imports: u32,
    /// The value row of its `entries` array.
    pub entries: u32,
    /// The id list of its `extraConstNames`.
    pub extra: u32,
    /// Its constants: `[start, end)` of the constant table.
    pub consts: (u32, u32),
    /// The module row it belongs to (0 in a module pack; a package pack holds its modules'
    /// parts in order).
    pub module: u32,
}

fn put_str(b: &mut Vec<u8>, s: &str) {
    b.extend_from_slice(&(s.len() as u32).to_le_bytes());
    b.extend_from_slice(s.as_bytes());
}

/// The `PARTS` section: each part file's header.
pub(crate) fn parts_section(parts: &[PartInfo]) -> Section {
    let mut b = Vec::new();
    for p in parts {
        b.push(p.level);
        b.push(p.version);
        b.push(p.flags);
        b.push(p.is_module as u8);
        b.extend_from_slice(&p.base_addr.to_le_bytes());
        for w in [
            p.imports, p.entries, p.extra, p.consts.0, p.consts.1, p.module,
        ] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        put_str(&mut b, &p.lean_version);
        put_str(&mut b, &p.githash);
    }
    Section {
        kind: SectionKind::Parts,
        level: 0,
        rows: parts.len() as u64,
        bytes: b,
    }
}

/// The part headers of a pack's `PARTS` section, each read with its bounds checked (each module's those that a
/// module has, in their order: [`Pack::open`]).
pub fn part_infos(pack: &Pack) -> Result<Vec<PartInfo>> {
    let (b, n) = pack.section(SectionKind::Parts)?;
    let bad = || Error::Pack(PackError::Truncated("parts"));
    let mut at = 0usize;
    let mut take = |k: usize| -> Result<&[u8]> {
        let s = b
            .get(at..at.checked_add(k).ok_or_else(bad)?)
            .ok_or_else(bad)?;
        at += k;
        Ok(s)
    };
    // A part's constants are a range of the constant table, which its readers take as it is.
    let consts = pack.consts().map_or(0, |c| c.len());
    let mut out = Vec::new();
    for id in 0..n {
        let h = take(crate::raw::PART_HEAD_LEN)?;
        let (level, version, flags, is_module) = (h[0], h[1], h[2], h[3] != 0);
        let base_addr = u64::from_le_bytes(h[4..12].try_into().expect("8 bytes"));
        let w =
            |i: usize| u32::from_le_bytes(h[12 + 4 * i..16 + 4 * i].try_into().expect("4 bytes"));
        let (imports, entries, extra, c0, c1, module) = (w(0), w(1), w(2), w(3), w(4), w(5));
        let mut s = || -> Result<String> {
            let len = u32::from_le_bytes(take(4)?.try_into().expect("4 bytes")) as usize;
            String::from_utf8(take(len)?.to_vec()).map_err(|_| bad())
        };
        let lean_version = s()?;
        let githash = s()?;
        if c0 > c1 || c1 > consts {
            return Err(Error::Pack(PackError::Range {
                table: SectionKind::Parts,
                id,
            }));
        }
        out.push(PartInfo {
            level,
            version,
            flags,
            base_addr,
            lean_version,
            githash,
            is_module,
            imports,
            entries,
            extra,
            consts: (c0, c1),
            module,
        });
    }
    Ok(out)
}

/// The import statements of a part whose `imports` is the value row `row` ([`PartInfo::imports`]): each module, and whether it's imported by
/// `import all`, `public import` and `meta import`. No object is made of them.
pub fn imports_in(pack: &Pack, row: u32) -> Result<Vec<(Name, [bool; 3])>> {
    use crate::format::{Ref, value_kind};
    let (values, names) = (pack.values()?, TermTables::of(pack)?);
    let bad = |what: &str| Error::Pack(PackError::Directory(what.into()));
    let all = values.get(row)?;
    if all.kind != value_kind::ARRAY {
        return Err(bad("a part's imports are no array"));
    }
    let import = |import: std::result::Result<Ref, PackError>| {
        let Ref::Value(import) = import? else {
            return Err(bad("an import that is not an `Import`"));
        };
        let import = values.get(import)?;
        let (Ref::Name(module), [all, exported, meta, ..]) = (import.field(0)?, import.scalars)
        else {
            return Err(bad("an import without a module or its flags"));
        };
        let how = [*all != 0, *exported != 0, *meta != 0];
        Ok((names.kept_name(module)?, how))
    };
    all.fields().map(import).collect()
}

/// The pack being written.
struct Enc {
    values: ValueTable,
    lists: ListTable,
    decls: DeclTables,
    parts: Vec<PartInfo>,
}

type Dec<'a, 'b, 's> = Decoder<'a, TermsSink<'b, Builder<'s>>>;

/// `p` as a `Name` when it is one: `Name.str`/`Name.num` objects all the way down to
/// `anonymous`, each holding the hash Lean computes from its components.
fn try_name(
    img: &Image,
    b: &mut Builder<'_>,
    cache: &mut FxHashMap<u64, Option<u32>>,
    p: Ptr,
) -> Option<NameId> {
    if p.is_scalar() {
        return (p.unbox() == Some(0)).then_some(NameId::ANONYMOUS);
    }
    if let Some(c) = cache.get(&p.0) {
        return c.map(NameId);
    }
    let r = (|| {
        let o = img.obj(p).ok()?;
        if !o.is_ctor() || o.num_objs() != 2 || o.scalars().len() != 8 {
            return None;
        }
        let stored = u64::from_le_bytes(o.scalars().try_into().ok()?);
        let pre = try_name(img, b, cache, o.field(0).ok()?)?;
        let ph = b.name_hash(pre);
        match o.tag() {
            1 => {
                let s = img.str(o.field(1).ok()?).ok()?;
                let h = slean_base::names::hash(ph, slean_base::names::Part::Str(s));
                (h == stored).then(|| b.mk_name_str(pre, s))
            }
            2 => {
                let at = o.field(1).ok()?;
                let n = b.mk_name_number_of(&img.nat(at).ok()?);
                // (Lean has a number below 2^63 in the word itself, and gets it back so)
                let in_word = matches!(n, slean_term::NameNumber::Small(n) if n < 1 << 63);
                let named = b.intern_name(slean_term::NameView::Num(pre, n));
                (at.is_scalar() == in_word && b.name_hash(named) == stored).then_some(named)
            }
            _ => None,
        }
    })();
    cache.insert(p.0, r.map(|n| n.0));
    r
}

/// Whether `o` has an `Expr` constructor's shape: its tag, object field count and scalar area. (A binder's ends with its
/// flag, the ninth byte, where the Lean that made it has no small allocator, and at a whole word else.)
fn expr_shaped(o: &slean_olean::image::Obj<'_>) -> bool {
    const FIELDS: [usize; 12] = [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3];
    let (t, scalars) = (o.tag() as usize, o.scalars().len());
    let whole = if matches!(t, 6..=8) {
        matches!(scalars, 9 | 16)
    } else {
        scalars == 8
    };
    o.is_ctor() && t < 12 && o.num_objs() == FIELDS[t] && whole
}

/// The objects reached from `roots` (stopping at names and at objects that decode as
/// expressions) whose shape is an expression's and that decode as one: the candidates
/// [`verify_exprs`] checks.
fn expr_candidates(
    img: &Image,
    dec: &mut Dec<'_, '_, '_>,
    names: &mut FxHashMap<u64, Option<u32>>,
    roots: &[Ptr],
) -> Result<Vec<(u64, ExprId)>> {
    let mut seen: FxHashMap<u64, ()> = FxHashMap::default();
    let mut out = Vec::new();
    let mut stack: Vec<Ptr> = roots.iter().copied().filter(|p| !p.is_scalar()).collect();
    while let Some(p) = stack.pop() {
        if seen.insert(p.0, ()).is_some() {
            continue;
        }
        if try_name(img, dec.sink.0, names, p).is_some() {
            continue;
        }
        let o = img.obj(p)?;
        if expr_shaped(&o)
            && let Ok(e) = dec.expr(p)
        {
            out.push((p.0, e));
            continue;
        }
        let tag = o.tag();
        let kids: Vec<Ptr> = if o.is_ctor() {
            o.fields().collect()
        } else if tag == TAG_ARRAY {
            (0..o.array_len()?)
                .map(|i| o.array_get(i))
                .collect::<std::result::Result<_, _>>()?
        } else if tag == TAG_THUNK || tag == TAG_TASK {
            vec![o.value()?]
        } else {
            vec![]
        };
        for c in kids {
            if !c.is_scalar() {
                check_child(p, c)?;
                stack.push(c);
            }
        }
    }
    Ok(out)
}

/// The candidates whose decoded expression re-encodes to their exact scalar bytes, as many as they have ([`expr_shaped`]).
fn verify_exprs(
    img: &Image,
    b: &Builder<'_>,
    candidates: &[(u64, ExprId)],
) -> Result<FxHashMap<u64, ExprId>> {
    let mut encd = Encoder::new(b);
    let mut ok = FxHashMap::default();
    for &(addr, e) in candidates {
        // An object that decodes as an expression Lean could not have made (more loose bound
        // variables than its data can hold: Aesop.BuiltinRules.Assumption) is not one.
        let Ok((child, _)) = encd.expr(e) else {
            continue;
        };
        let Child::Obj(Hid::Enc(i)) = child else {
            continue;
        };
        let EncNode::Ctor { tag, scalars, .. } = &encd.nodes[i as usize] else {
            continue;
        };
        let o = img.obj(Ptr(addr))?;
        if *tag == o.tag() && scalars.starts_with(o.scalars()) {
            ok.insert(addr, e);
        }
    }
    Ok(ok)
}

fn ref_of(memo: &FxHashMap<u64, u64>, p: Ptr) -> Ref {
    match p.unbox() {
        Some(v) => Ref::Scalar(v),
        None => Ref::decode(memo[&p.0]).expect("memoized"),
    }
}

/// What the object of the tag `tag` is that no pack holds. (spec 017 FR51: what's read of a module's file is there once for all, and nobody may
/// change it, as a program does with a cell or a promise.)
fn no_data(tag: u8) -> String {
    let what = match tag {
        TAG_REF => "a mutable reference (`IO.Ref`)",
        TAG_PROMISE => "a promise (`IO.Promise`)",
        _ => return format!("an object of tag {tag}"),
    };
    format!(
        "{what}. One possible cause of this error is an entry of a persistent environment extension that has one in it."
    )
}

/// The value of `root`: children first, deduplicated, typed where it provably is a term.
fn value(
    img: &Image,
    b: &mut Builder<'_>,
    enc: &mut Enc,
    names: &mut FxHashMap<u64, Option<u32>>,
    exprs: &FxHashMap<u64, ExprId>,
    memo: &mut FxHashMap<u64, u64>,
    root: Ptr,
) -> Result<Ref> {
    if root.is_scalar() {
        return Ok(ref_of(memo, root));
    }
    let mut stack: Vec<(Ptr, bool)> = vec![(root, false)];
    while let Some((p, done)) = stack.pop() {
        if p.is_scalar() || memo.contains_key(&p.0) {
            continue;
        }
        if let Some(&e) = exprs.get(&p.0) {
            memo.insert(p.0, Ref::Expr(e.0).encode());
            continue;
        }
        if let Some(n) = try_name(img, b, names, p) {
            memo.insert(p.0, Ref::Name(n.0).encode());
            continue;
        }
        let o = img.obj(p)?;
        let tag = o.tag();
        let kids: Vec<Ptr> = if o.is_ctor() {
            o.fields().collect()
        } else if tag == TAG_ARRAY {
            (0..o.array_len()?)
                .map(|i| o.array_get(i))
                .collect::<std::result::Result<_, _>>()?
        } else if tag == TAG_THUNK || tag == TAG_TASK {
            vec![o.value()?]
        } else {
            vec![]
        };
        if !done {
            stack.push((p, true));
            for &c in kids.iter().rev() {
                if !c.is_scalar() && !memo.contains_key(&c.0) {
                    check_child(p, c)?;
                    stack.push((c, false));
                }
            }
            continue;
        }
        let refs: Vec<Ref> = kids.iter().map(|&c| ref_of(memo, c)).collect();
        let r = if o.is_ctor() {
            // (in whole words, as the small allocator's objects are: a Lean without it ends one with its last scalar)
            let mut scalars = std::borrow::Cow::Borrowed(o.scalars());
            let whole = scalars.len().next_multiple_of(8);
            if scalars.len() != whole {
                scalars.to_mut().resize(whole, 0);
            }
            Ref::Value(enc.values.intern(value_kind::CTOR, tag, &refs, &scalars)?)
        } else if tag == TAG_ARRAY {
            Ref::Value(enc.values.intern(value_kind::ARRAY, 0, &refs, &[])?)
        } else if tag == TAG_SCALAR_ARRAY {
            let (elem, bytes) = o.sarray()?;
            let elem = u8::try_from(elem)
                .map_err(|_| Error::Unstorable(format!("scalar array element size {elem}")))?;
            Ref::Value(enc.values.intern(value_kind::SARRAY, elem, &[], bytes)?)
        } else if tag == TAG_STRING {
            Ref::Str(b.intern_str(o.str()?).0)
        } else if tag == TAG_MPZ {
            let (neg, limbs) = o.mpz_limbs()?;
            let bytes: Vec<u8> = limbs.iter().flat_map(|l| l.to_le_bytes()).collect();
            Ref::Nat(enc.values.intern(value_kind::NAT, neg as u8, &[], &bytes)?)
        } else if tag == TAG_THUNK || tag == TAG_TASK {
            Ref::Value(enc.values.intern(value_kind::THUNK, tag, &refs, &[])?)
        } else {
            return Err(Error::Unstorable(no_data(tag)));
        };
        memo.insert(p.0, r.encode());
    }
    Ok(ref_of(memo, root))
}

fn hints_scalar(h: &ReducibilityHints) -> u64 {
    match h {
        ReducibilityHints::Opaque => 0,
        ReducibilityHints::Abbrev => 1,
        ReducibilityHints::Regular(n) => 2 + *n as u64,
    }
}

fn name_array(v: &mut ValueTable, ns: &[NameId]) -> Result<Ref> {
    let refs: Vec<Ref> = ns.iter().map(|n| Ref::Name(n.0)).collect();
    Ok(Ref::Value(v.intern(value_kind::ARRAY, 0, &refs, &[])?))
}

/// A number of a constant (its parameters, its fields), stored as the boxed scalar it is; Lean
/// stores one of 2^63 or more otherwise, and a pack none (spec 017 FR71).
fn count(n: u64) -> Result<Ref> {
    Ref::scalar(n)
        .ok_or_else(|| Error::Unstorable(format!("a constant's number past 63 bits: {n}")))
}

/// A constant's row: its kind's own fields in one value row (`extra`).
fn const_row(
    enc: &mut Enc,
    ci: &ConstantInfo<NameId, ExprId>,
    level: u8,
    module: u32,
) -> Result<ConstRow> {
    use const_kind::*;
    let cv = ci.cval();
    let lp: Vec<u32> = cv.level_params.iter().map(|n| n.0).collect();
    let level_params = enc.lists.intern(&lp)?;
    let v = &mut enc.values;
    let ctor = |v: &mut ValueTable, k: u8, refs: &[Ref]| v.intern(value_kind::CTOR, k, refs, &[]);
    let (kind, flags, value, extra) = match ci {
        ConstantInfo::Axiom(AxiomVal { is_unsafe, .. }) => (AXIOM, *is_unsafe as u8, NONE, NONE),
        ConstantInfo::Defn(DefinitionVal {
            value,
            hints,
            safety,
            all,
            ..
        }) => {
            let all = name_array(v, all)?;
            let x = ctor(v, DEFN, &[all, Ref::Scalar(hints_scalar(hints))])?;
            (DEFN, *safety as u8, value.0, x)
        }
        ConstantInfo::Thm(TheoremVal { value, all, .. }) => {
            let all = name_array(v, all)?;
            (THM, 0, value.0, ctor(v, THM, &[all])?)
        }
        ConstantInfo::Opaque(OpaqueVal {
            value,
            is_unsafe,
            all,
            ..
        }) => {
            let all = name_array(v, all)?;
            (OPAQUE, *is_unsafe as u8, value.0, ctor(v, OPAQUE, &[all])?)
        }
        ConstantInfo::Quot(QuotVal { kind, .. }) => (QUOT, *kind as u8, NONE, NONE),
        ConstantInfo::Induct(InductiveVal {
            num_params,
            num_indices,
            all,
            ctors,
            num_nested,
            is_rec,
            is_unsafe,
            is_reflexive,
            ..
        }) => {
            let (all, ctors) = (name_array(v, all)?, name_array(v, ctors)?);
            let x = ctor(
                v,
                INDUCT,
                &[
                    all,
                    ctors,
                    count(*num_params)?,
                    count(*num_indices)?,
                    count(*num_nested)?,
                ],
            )?;
            let fl = (*is_rec as u8) | (*is_unsafe as u8) << 1 | (*is_reflexive as u8) << 2;
            (INDUCT, fl, NONE, x)
        }
        ConstantInfo::Ctor(ConstructorVal {
            induct,
            cidx,
            num_params,
            num_fields,
            is_unsafe,
            ..
        }) => {
            let x = ctor(
                v,
                CTOR,
                &[
                    Ref::Name(induct.0),
                    count(*cidx)?,
                    count(*num_params)?,
                    count(*num_fields)?,
                ],
            )?;
            (CTOR, *is_unsafe as u8, NONE, x)
        }
        ConstantInfo::Rec(RecursorVal {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            is_unsafe,
            ..
        }) => {
            let all = name_array(v, all)?;
            let rules: Vec<Ref> = rules
                .iter()
                .map(|r| {
                    let refs = [Ref::Name(r.ctor.0), count(r.nfields)?, Ref::Expr(r.rhs.0)];
                    Ok(Ref::Value(ctor(v, 0, &refs)?))
                })
                .collect::<Result<_>>()?;
            let rules = Ref::Value(v.intern(value_kind::ARRAY, 0, &rules, &[])?);
            let x = ctor(
                v,
                REC,
                &[
                    all,
                    rules,
                    count(*num_params)?,
                    count(*num_indices)?,
                    count(*num_motives)?,
                    count(*num_minors)?,
                ],
            )?;
            (REC, (*k as u8) | (*is_unsafe as u8) << 1, NONE, x)
        }
    };
    Ok(ConstRow {
        name: cv.name.0,
        kind,
        flags,
        level,
        level_params,
        ty: cv.ty.0,
        value,
        extra,
        module,
    })
}

/// What one part chain gives its module row: per part its constants' range, its imports, its
/// extra names, its entries and whether it is in the module system.
struct PartRows {
    consts: (u32, u32),
    imports: u32,
    extra: u32,
    entries: u32,
    is_module: bool,
}

fn encode_chain(
    img: &Image,
    b: &mut Builder<'_>,
    enc: &mut Enc,
    module: u32,
    first_level: u8,
) -> Result<Vec<PartRows>> {
    let mut names: FxHashMap<u64, Option<u32>> = FxHashMap::default();
    let mut datas = Vec::new();
    for part in img.parts() {
        let data = ModuleData::read(img, part.root())?;
        // (a pack keeps no list of names: spec 014 FR90)
        slean_olean::agree::listed(img, &data)?;
        datas.push(data);
    }
    // Pass 1: the constants (typed by position) and the expression candidates of the rest.
    let mut const_infos = Vec::new();
    let mut extras = Vec::new();
    let mut candidates = Vec::new();
    {
        let mut sink = TermsSink(&mut *b);
        let mut dec = Decoder::new(img, &mut sink);
        for md in &datas {
            let mut cs = Vec::with_capacity(md.constants.len());
            for &c in &md.constants {
                cs.push(dec.constant(c)?);
            }
            const_infos.push(cs);
            let mut ex = Vec::with_capacity(md.extra_const_names.len());
            for &n in &md.extra_const_names {
                ex.push(dec.name(n)?.0);
            }
            extras.push(ex);
            let o = img.ctor(md.ptr, "ModuleData")?;
            let roots = [o.field(0)?, o.field(4)?];
            candidates.extend(expr_candidates(img, &mut dec, &mut names, &roots)?);
        }
    }
    // Pass 2: which candidates are expressions.
    let exprs = verify_exprs(img, b, &candidates)?;
    // Pass 3: the rows.
    let mut memo: FxHashMap<u64, u64> = FxHashMap::default();
    let mut out = Vec::new();
    for (i, md) in datas.iter().enumerate() {
        let level = first_level + i as u8;
        let start = enc.decls.next_const(&Most::PACK)?;
        for ci in &const_infos[i] {
            let row = const_row(enc, ci, level, module)?;
            enc.decls.consts.push(row);
        }
        let end = enc.decls.next_const(&Most::PACK)?;
        let extra = enc.lists.intern(&extras[i])?;
        let o = img.ctor(md.ptr, "ModuleData")?;
        let as_value = |r: Ref| match r {
            Ref::Value(v) => v,
            _ => NONE,
        };
        let imports = as_value(value(
            img,
            b,
            enc,
            &mut names,
            &exprs,
            &mut memo,
            o.field(0)?,
        )?);
        let entries = as_value(value(
            img,
            b,
            enc,
            &mut names,
            &exprs,
            &mut memo,
            o.field(4)?,
        )?);
        out.push(PartRows {
            consts: (start, end),
            imports,
            extra,
            entries,
            is_module: md.is_module,
        });
        let h = img.parts()[i].header();
        enc.parts.push(PartInfo {
            level,
            version: h.version,
            flags: h.flags,
            base_addr: h.base_addr,
            lean_version: h.lean_version.clone(),
            githash: h.githash.clone(),
            is_module: md.is_module,
            imports,
            entries,
            extra,
            consts: (start, end),
            module,
        });
    }
    Ok(out)
}

/// The pack of `module`'s part chains: its data parts (`img`), then its IR parts (`ir`, when the module has them).
pub fn module_pack(
    module: &Name,
    img: &Image,
    ir: Option<&Image>,
    mut extra: Vec<Section>,
) -> Result<Vec<u8>> {
    // spec 017 DEC-10: the slot Lake fills with the module's records, last.
    extra.push(crate::lake_traces::slot_section());
    pack_of(Profile::Module, module, Some(img), ir, extra)
}

/// spec 017 FR46: the pack of the IR parts `ir` of `module`, both or the first, which `leanir` writes after the
/// module's own pack.
pub fn code_pack(module: &Name, ir: &Image) -> Result<Vec<u8>> {
    pack_of(Profile::Code, module, None, Some(ir), Vec::new())
}

/// The pack of `profile` of `module`: its data parts `img`, then its IR parts `ir`.
fn pack_of(
    profile: Profile,
    module: &Name,
    img: Option<&Image>,
    ir: Option<&Image>,
    extra: Vec<Section>,
) -> Result<Vec<u8>> {
    let store = Store::new();
    let mut b = store.builder();
    let mut enc = Enc {
        values: ValueTable::default(),
        lists: ListTable::new(),
        decls: DeclTables::default(),
        parts: Vec::new(),
    };
    // spec 017 FR45: the module's name, each part of it a string, as a file's path has it.
    let string = |n, part: names::Part<'_>| b.mk_name_str(n, &part.to_string());
    let mname = module.parts().fold(slean_term::NameId::ANONYMOUS, string).0;
    let mut chain = |img: Option<&Image>, level: Level| {
        img.map_or(Ok(Vec::new()), |img| {
            encode_chain(img, &mut b, &mut enc, 0, level as u8)
        })
    };
    let data = chain(img, Level::Exported)?;
    let code = chain(ir, Level::Ir)?;
    let first = data.first().or(code.first());
    let mut row = ModuleRow {
        name: mname,
        is_module: first.is_some_and(|p| p.is_module),
        imports: first.map_or(NONE, |p| p.imports),
        extra_const_names: first.map_or(0, |p| p.extra),
        ir: [NONE, NONE],
        ..Default::default()
    };
    for (i, p) in data.iter().enumerate().take(3) {
        row.consts[i] = p.consts;
        row.entries[i] = p.entries;
    }
    for (i, p) in code.iter().enumerate().take(2) {
        row.ir[i] = p.entries;
    }
    enc.decls.modules.push(row);
    // The unused tail of each kind's last block of ids goes back, so that the counts are the
    // ids in use (one builder: no hole below them).
    b.give_back();
    let frozen = store.freeze();
    let mut sections = crate::terms::sections(&frozen, frozen.counts(), &Most::PACK)?;
    sections.extend(write::value_sections(&enc.values)?);
    sections.push(write::list_section(&enc.lists));
    sections.extend(write::decl_sections(&enc.decls));
    sections.push(parts_section(&enc.parts));
    sections.extend(extra);
    let toolchain = enc.parts.first().map_or("", |p| p.lean_version.as_str());
    Ok(write::to_bytes(profile, toolchain, &sections).0)
}

// ----- Back to the files -----

/// A pack's term rows as slean-olean's encoder reads them.
impl TermRows for TermTables<'_> {
    fn read_str(&self, s: StrId) -> slean_olean::Result<&str> {
        self.str(s.0).map_err(unreadable)
    }
    fn read_name(&self, n: NameId) -> slean_olean::Result<NameView> {
        Ok(self.name(n.0).map_err(unreadable)?.view())
    }
    fn read_level(&self, l: LevelId) -> slean_olean::Result<LevelView> {
        self.level(l.0).map_err(unreadable)
    }
    fn read_levels(&self, ls: LevelsId) -> slean_olean::Result<Vec<LevelId>> {
        self.levels(ls.0).map_err(unreadable)
    }
    fn read_nat(&self, n: NatId) -> slean_olean::Result<Vec<u64>> {
        Ok(self.nat(n.0).map_err(unreadable)?.limbs().to_vec())
    }
    fn read_mdata(&self, m: MDataId) -> slean_olean::Result<KVMap> {
        self.mdata(m.0).map_err(unreadable)
    }
    fn read_syntax(&self, s: SyntaxId) -> slean_olean::Result<SyntaxNode> {
        self.syntax(s.0).map_err(unreadable)
    }
    fn read_expr(&self, e: ExprId) -> slean_olean::Result<ExprView> {
        self.expr(e.0).map_err(unreadable)
    }
}

/// A row that can't be read, as slean-olean says it.
fn unreadable(e: PackError) -> slean_olean::error::Error {
    slean_olean::error::Error::Corrupt(e.to_string())
}

/// The objects of a pack as one graph for slean-olean's compactor: typed terms through the
/// encoder, value rows as they are, the module data and constants rebuilt from their rows.
struct PackGraph<'a> {
    enc: &'a Encoder<'a, TermTables<'a>>,
    values: crate::raw::Values<'a>,
    /// Typed references, encoded ahead.
    typed: FxHashMap<u64, Child<Hid>>,
    /// Nodes built for each part's `ModuleData` and its arrays.
    built: Vec<Node<'static, PId>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum PId {
    Enc(u32),
    Val(u32),
    Built(u32),
}

fn lift(c: Child<Hid>) -> Child<PId> {
    match c {
        Child::Scalar(w) => Child::Scalar(w),
        Child::Obj(Hid::Enc(i)) => Child::Obj(PId::Enc(i)),
        Child::Obj(Hid::Src(_)) => unreachable!("the encoder of a pack has no source image"),
    }
}

impl PackGraph<'_> {
    fn child(&self, r: Ref) -> Child<PId> {
        match r {
            Ref::Scalar(v) => Child::Scalar((v << 1) | 1),
            Ref::Value(v) | Ref::Nat(v) => Child::Obj(PId::Val(v)),
            _ => lift(self.typed[&r.encode()]),
        }
    }
}

impl ObjGraph for PackGraph<'_> {
    type Id = PId;
    fn node(&self, id: PId) -> slean_olean::error::Result<Node<'_, PId>> {
        Ok(match id {
            PId::Enc(i) => match &self.enc.nodes[i as usize] {
                EncNode::Ctor {
                    tag,
                    fields,
                    scalars,
                } => Node::Ctor {
                    tag: *tag,
                    fields: fields.iter().map(|&c| lift(c)).collect(),
                    scalars,
                },
                EncNode::Array(cs) => Node::Array(cs.iter().map(|&c| lift(c)).collect()),
                EncNode::String(s) => Node::String(s.as_bytes(), s.chars().count() as u64),
                EncNode::Mpz(neg, limbs) => Node::Mpz(*neg, limbs.clone()),
            },
            PId::Val(v) => {
                let row = self.values.get(v).map_err(unreadable)?;
                let refs = row
                    .fields()
                    .map(|r| r.map(|r| self.child(r)))
                    .collect::<std::result::Result<Vec<_>, _>>()
                    .map_err(unreadable)?;
                match row.kind {
                    value_kind::CTOR => Node::Ctor {
                        tag: row.tag,
                        fields: refs,
                        scalars: row.scalars,
                    },
                    value_kind::ARRAY => Node::Array(refs),
                    value_kind::SARRAY => Node::ScalarArray(row.tag, row.scalars),
                    value_kind::NAT => {
                        let limbs = row
                            .scalars
                            .chunks(8)
                            .map(|c| {
                                let mut w = [0u8; 8];
                                w[..c.len()].copy_from_slice(c);
                                u64::from_le_bytes(w)
                            })
                            .collect();
                        Node::Mpz(row.tag != 0, limbs)
                    }
                    value_kind::THUNK => {
                        let c = *refs.first().ok_or_else(|| {
                            slean_olean::error::Error::Corrupt(
                                "a thunk row without its value".into(),
                            )
                        })?;
                        match row.tag {
                            TAG_TASK => Node::Task(c),
                            _ => Node::Thunk(c),
                        }
                    }
                    k => {
                        return Err(slean_olean::error::Error::Corrupt(format!(
                            "value row {v} of kind {k}"
                        )));
                    }
                }
            }
            PId::Built(i) => match &self.built[i as usize] {
                Node::Ctor {
                    tag,
                    fields,
                    scalars,
                } => Node::Ctor {
                    tag: *tag,
                    fields: fields.clone(),
                    scalars,
                },
                Node::Array(cs) => Node::Array(cs.clone()),
                Node::String(b, n) => Node::String(b, *n),
                _ => unreachable!("only constructors, arrays and strings are built"),
            },
        })
    }
}

/// The `ConstantInfo` of a constant row, its kind's fields read back from its `extra` row.
pub fn const_info(
    row: &ConstRow,
    lists: &crate::raw::Lists<'_>,
    values: &crate::raw::Values<'_>,
) -> Result<ConstantInfo<NameId, ExprId>> {
    use const_kind::*;
    let bad = |m: &str| Error::Pack(PackError::Header(format!("constant row: {m}")));
    let cv = ConstantVal {
        name: NameId(row.name),
        level_params: lists.get(row.level_params)?.map(NameId).collect(),
        ty: ExprId(row.ty),
    };
    let extra = || -> Result<Vec<Ref>> {
        if row.extra == NONE {
            return Err(bad("no extra row"));
        }
        Ok(values
            .get(row.extra)?
            .fields()
            .collect::<std::result::Result<Vec<_>, _>>()?)
    };
    let names = |r: Ref| -> Result<Vec<NameId>> {
        let Ref::Value(v) = r else {
            return Err(bad("a name array"));
        };
        values
            .get(v)?
            .fields()
            .map(|f| match f? {
                Ref::Name(n) => Ok(NameId(n)),
                _ => Err(bad("a name")),
            })
            .collect()
    };
    let scalar = |r: Ref| match r {
        Ref::Scalar(v) => Ok(v),
        _ => Err(bad("a scalar")),
    };
    let value = || {
        if row.value == NONE {
            Err(bad("no value"))
        } else {
            Ok(ExprId(row.value))
        }
    };
    Ok(match row.kind {
        AXIOM => ConstantInfo::Axiom(AxiomVal {
            cval: cv,
            is_unsafe: row.flags != 0,
        }),
        DEFN => {
            let x = extra()?;
            let [all, h] = x.as_slice() else {
                return Err(bad("a definition's fields"));
            };
            let hints = match scalar(*h)? {
                0 => ReducibilityHints::Opaque,
                1 => ReducibilityHints::Abbrev,
                n => ReducibilityHints::Regular(
                    u32::try_from(n - 2).map_err(|_| bad("a definition height"))?,
                ),
            };
            ConstantInfo::Defn(DefinitionVal {
                cval: cv,
                value: value()?,
                hints,
                safety: DefinitionSafety::from_u8(row.flags)
                    .ok_or_else(|| bad("a definition's safety"))?,
                all: names(*all)?,
            })
        }
        THM => {
            let x = extra()?;
            let [all] = x.as_slice() else {
                return Err(bad("a theorem's fields"));
            };
            ConstantInfo::Thm(TheoremVal {
                cval: cv,
                value: value()?,
                all: names(*all)?,
            })
        }
        OPAQUE => {
            let x = extra()?;
            let [all] = x.as_slice() else {
                return Err(bad("an opaque's fields"));
            };
            ConstantInfo::Opaque(OpaqueVal {
                cval: cv,
                value: value()?,
                is_unsafe: row.flags != 0,
                all: names(*all)?,
            })
        }
        QUOT => ConstantInfo::Quot(QuotVal {
            cval: cv,
            kind: QuotKind::from_u8(row.flags).ok_or_else(|| bad("a quotient constant's kind"))?,
        }),
        INDUCT => {
            let x = extra()?;
            let [all, ctors, np, ni, nn] = x.as_slice() else {
                return Err(bad("an inductive's fields"));
            };
            ConstantInfo::Induct(InductiveVal {
                cval: cv,
                num_params: scalar(*np)?,
                num_indices: scalar(*ni)?,
                all: names(*all)?,
                ctors: names(*ctors)?,
                num_nested: scalar(*nn)?,
                is_rec: row.flags & 1 != 0,
                is_unsafe: row.flags & 2 != 0,
                is_reflexive: row.flags & 4 != 0,
            })
        }
        CTOR => {
            let x = extra()?;
            let [Ref::Name(induct), cidx, np, nf] = x.as_slice() else {
                return Err(bad("a constructor's fields"));
            };
            ConstantInfo::Ctor(ConstructorVal {
                cval: cv,
                induct: NameId(*induct),
                cidx: scalar(*cidx)?,
                num_params: scalar(*np)?,
                num_fields: scalar(*nf)?,
                is_unsafe: row.flags != 0,
            })
        }
        REC => {
            let x = extra()?;
            let [all, Ref::Value(rules), np, ni, nmo, nmi] = x.as_slice() else {
                return Err(bad("a recursor's fields"));
            };
            let mut rs = Vec::new();
            for r in values.get(*rules)?.fields() {
                let Ref::Value(rv) = r? else {
                    return Err(bad("a recursor rule"));
                };
                let f = values
                    .get(rv)?
                    .fields()
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let [Ref::Name(c), n, Ref::Expr(rhs)] = f.as_slice() else {
                    return Err(bad("a recursor rule's fields"));
                };
                rs.push(RecursorRule {
                    ctor: NameId(*c),
                    nfields: scalar(*n)?,
                    rhs: ExprId(*rhs),
                });
            }
            ConstantInfo::Rec(RecursorVal {
                cval: cv,
                all: names(*all)?,
                num_params: scalar(*np)?,
                num_indices: scalar(*ni)?,
                num_motives: scalar(*nmo)?,
                num_minors: scalar(*nmi)?,
                rules: rs,
                k: row.flags & 1 != 0,
                is_unsafe: row.flags & 2 != 0,
            })
        }
        k => return Err(bad(&format!("kind {k}"))),
    })
}

/// The part files of every module of `pack`, in order (each module's data parts, then its IR
/// parts), as Lean writes them.
pub fn module_files(pack: &Pack) -> Result<Vec<(PartInfo, Vec<u8>)>> {
    let mut out = Vec::new();
    files_of(pack, &|_| true, &mut |p, b| {
        out.push((p.clone(), b));
        Ok(())
    })?;
    Ok(out)
}

/// [`module_files`] of one module of `pack` (its module row): what its own module pack gives back.
pub fn module_files_of(pack: &Pack, module: u32) -> Result<Vec<(PartInfo, Vec<u8>)>> {
    let mut out = Vec::new();
    files_of(pack, &|p| p.module == module, &mut |p, b| {
        out.push((p.clone(), b));
        Ok(())
    })?;
    Ok(out)
}

/// The `ConstTrie` that `writeModule` stores beside a module's names (lean4 src/Lean/ConstTrie.lean,
/// `ofArrays` and `ofNames`): a node for each name and each of its prefixes, a node's children
/// sorted by their keys' hashes, the last of a repeated name's values kept. `names` come with the
/// values (`Unit`'s for the extra names); `node` builds an object. Built from the deepest names up,
/// so a long name takes no stack.
fn const_trie(
    t: &TermTables<'_>,
    names: &[(NameId, Child<PId>)],
    mut key: impl FnMut(NameId) -> Result<Child<PId>>,
    mut node: impl FnMut(Node<'static, PId>) -> Child<PId>,
) -> Result<Child<PId>> {
    let parent = |n: NameId| -> Result<NameId> {
        Ok(match t.read_name(n)? {
            slean_term::NameView::Anonymous => NameId::ANONYMOUS,
            slean_term::NameView::Str(p, _) | slean_term::NameView::Num(p, _) => p,
        })
    };
    let mut values: FxHashMap<NameId, Child<PId>> = FxHashMap::default();
    // Each prefix with its number of components, once.
    let mut depth: FxHashMap<NameId, u32> = FxHashMap::default();
    depth.insert(NameId::ANONYMOUS, 0);
    let mut order = vec![NameId::ANONYMOUS];
    let mut path = Vec::new();
    for &(n, v) in names {
        values.insert(n, v);
        let mut cur = n;
        while !depth.contains_key(&cur) {
            path.push(cur);
            cur = parent(cur)?;
        }
        let mut d = depth[&cur];
        while let Some(p) = path.pop() {
            d += 1;
            depth.insert(p, d);
            order.push(p);
        }
    }
    order.sort_by_key(|n| std::cmp::Reverse(depth[n]));
    let mut children: FxHashMap<NameId, Vec<(u64, Child<PId>)>> = FxHashMap::default();
    for n in order {
        let mut cs = children.remove(&n).unwrap_or_default();
        // (names of one hash are where Lean's sort leaves them, which isn't where they were)
        slean_base::sort::qsort(&mut cs, |a, b| a.0 < b.0);
        let cs: Vec<Child<PId>> = cs.into_iter().map(|(_, c)| c).collect();
        let k = key(n)?;
        let (tag, fields) = match values.get(&n) {
            Some(&v) if cs.is_empty() => (0, vec![k, v]),
            Some(&v) => (2, vec![k, v, node(Node::Array(cs))]),
            None => (1, vec![k, node(Node::Array(cs))]),
        };
        let c = node(Node::Ctor {
            tag,
            fields,
            scalars: &[],
        });
        if n == NameId::ANONYMOUS {
            return Ok(c);
        }
        let of = children.entry(parent(n)?).or_default();
        of.push((t.name(n.0)?.hash(), c));
    }
    unreachable!("the anonymous name comes last")
}

/// The part file of level `level` of one module of `pack` (its module row), as [`module_files_of`] gives it, if it has that part.
/// Those after it aren't made: no byte of it depends on them, as on the ones before it.
fn module_file_of(pack: &Pack, module: u32, level: u8) -> Result<Option<Vec<u8>>> {
    let chain = if level < Level::Ir as u8 {
        Level::Exported
    } else {
        Level::Ir
    };
    let up_to_it = chain as u8..=level;
    let mut file = None;
    let select = |p: &PartInfo| p.module == module && up_to_it.contains(&p.level);
    files_of(pack, &select, &mut |p, b| {
        file = (p.level == level).then_some(b);
        Ok(())
    })?;
    Ok(file)
}

/// spec 035 FR16: [`module_files`], each file given to `f` once written, in the same order, so
/// that a caller writing them out holds one at a time (an install of Mathlib's object held all of them:
/// 25 GB). An error of `f` stops it.
pub fn for_each_module_file(
    pack: &Pack,
    mut f: impl FnMut(&PartInfo, Vec<u8>) -> Result<()>,
) -> Result<()> {
    files_of(pack, &|_| true, &mut f)
}

fn files_of(
    pack: &Pack,
    select: &dyn Fn(&PartInfo) -> bool,
    give: &mut dyn FnMut(&PartInfo, Vec<u8>) -> Result<()>,
) -> Result<()> {
    // (the rows themselves, and no copy of them all: a package's pack has those of all its modules)
    let tt = TermTables::of(pack)?;
    let parts: Vec<PartInfo> = part_infos(pack)?
        .into_iter()
        .filter(|p| select(p))
        .collect();
    let consts = pack.consts()?;
    let lists = pack.lists()?;
    // Each module's data parts are one chain of files and its IR parts another; a package pack
    // holds its modules' parts in order, so a part at the first level of its kind starts a chain.
    let mut chains: Vec<Vec<&PartInfo>> = Vec::new();
    for p in &parts {
        if chains.is_empty() || p.level == Level::Exported as u8 || p.level == Level::Ir as u8 {
            chains.push(Vec::new());
        }
        chains.last_mut().expect("a chain").push(p);
    }
    // spec 035 FR13: each chain's objects encoded by an encoder of its own, dropped once its files
    // are written (one encoder of every part's objects held a Mathlib object's: 19 GB).
    for chain in chains {
        let values = pack.values()?;
        let mut enc = Encoder::new(&tt);
        // Every typed reference the value rows the chain's parts reach hold, encoded ahead: the
        // graph is read-only.
        let mut typed: FxHashMap<u64, Child<Hid>> = FxHashMap::default();
        let mut seen = slean_base::hash::table::FxHashSet::default();
        let mut rows: Vec<u32> = chain.iter().flat_map(|p| [p.imports, p.entries]).collect();
        while let Some(v) = rows.pop() {
            if v == NONE || !seen.insert(v) {
                continue;
            }
            for r in values.get(v)?.fields() {
                let r = r?;
                if let Ref::Value(c) | Ref::Nat(c) = r {
                    rows.push(c);
                    continue;
                }
                let w = r.encode();
                if typed.contains_key(&w) {
                    continue;
                }
                let c = match r {
                    Ref::Name(n) => enc.name(NameId(n))?,
                    Ref::Expr(e) => enc.expr(ExprId(e))?.0,
                    Ref::Level(l) => enc.level(LevelId(l))?.0,
                    Ref::Str(s) => enc.str_id(StrId(s))?,
                    _ => continue,
                };
                typed.insert(w, c);
            }
        }
        // Each part's `ModuleData`: its constants and names through the encoder, the rest rows.
        let mut built: Vec<Node<'static, PId>> = Vec::new();
        let mut roots = Vec::with_capacity(chain.len());
        let push = |built: &mut Vec<Node<'static, PId>>, n: Node<'static, PId>| {
            built.push(n);
            Child::Obj(PId::Built(built.len() as u32 - 1))
        };
        for p in &chain {
            let (mut cs, mut ns) = (Vec::new(), Vec::new());
            let mut consts_named: Vec<(NameId, Child<PId>)> = Vec::new();
            let mut extra_named: Vec<NameId> = Vec::new();
            for id in p.consts.0..p.consts.1 {
                let row = consts.get(id)?;
                let ci = const_info(&row, &lists, &values)?;
                let c = lift(enc.constant(&ci)?);
                consts_named.push((NameId(row.name), c));
                cs.push(c);
                ns.push(lift(enc.name(NameId(row.name))?));
            }
            let mut extra = Vec::new();
            for n in lists.get(p.extra)? {
                extra_named.push(NameId(n));
                extra.push(lift(enc.name(NameId(n))?));
            }
            let row_or_empty = |built: &mut Vec<Node<'static, PId>>, v: u32| {
                if v == NONE {
                    push(built, Node::Array(Vec::new()))
                } else {
                    Child::Obj(PId::Val(v))
                }
            };
            let imports = row_or_empty(&mut built, p.imports);
            let entries = row_or_empty(&mut built, p.entries);
            let names = push(&mut built, Node::Array(ns));
            let constants = push(&mut built, Node::Array(cs));
            let extra = push(&mut built, Node::Array(extra));
            let scalars: &'static [u8] = if p.is_module {
                &[1, 0, 0, 0, 0, 0, 0, 0]
            } else {
                &[0; 8]
            };
            let mut fields = vec![imports, names, constants, extra, entries];
            if p.version == 4 {
                // Format 4 (v4.37) adds `constTrie?` and `extraConstTrie?`, which Lean's import takes
                // to be there (`data.constTrie?.get!`).
                let unit = Child::Scalar(1);
                for named in [
                    consts_named,
                    extra_named.iter().map(|&n| (n, unit)).collect(),
                ] {
                    let t = const_trie(
                        &tt,
                        &named,
                        |n| Ok(lift(enc.name(n)?)),
                        |n| push(&mut built, n),
                    )?;
                    fields.push(push(
                        &mut built,
                        Node::Ctor {
                            tag: 1,
                            fields: vec![t],
                            scalars: &[],
                        },
                    ));
                }
            }
            roots.push(push(
                &mut built,
                Node::Ctor {
                    tag: 0,
                    fields,
                    scalars,
                },
            ));
        }
        let graph = PackGraph {
            enc: &enc,
            values,
            typed,
            built,
        };
        let mut c = Compactor::new(chain[0].base_addr);
        // A pack's terms are hash-consed: equal bignums are one, as the files' objects are once
        // every bignum equal by value is shared (Lean writes each heap bignum once per identity).
        c.share_mpz = true;
        for (p, root) in chain.iter().zip(roots) {
            let bytes = c.write_part(
                &graph,
                root,
                &p.lean_version,
                &p.githash,
                p.flags,
                p.version,
            )?;
            give(p, bytes)?;
        }
    }
    Ok(())
}

/// Every module of `pack`, in row order.
pub fn module_names(pack: &Pack) -> Result<Vec<Name>> {
    let modules = pack.modules()?;
    let tt = TermTables::of(pack)?;
    let name = |row| Ok(tt.kept_name(modules.get(row)?.name)?);
    (0..modules.len()).map(name).collect()
}

/// A module pack's module and its content id (the pack's, first 16 bytes).
pub fn module_identity(pack: &Pack) -> Result<(Name, [u8; 16])> {
    let m = pack.modules()?.get(0)?;
    let name = TermTables::of(pack)?.kept_name(m.name)?;
    let mut id = [0u8; 16];
    id.copy_from_slice(&pack.content_id[..16]);
    Ok((name, id))
}

/// The proof-term cache section of a pack, if it has one (spec 017 FR48 tier 2: entries sorted by
/// key, [`crate::records::proof_cache_record`]'s layout).
pub fn proof_cache(pack: &Pack) -> Option<&[u8]> {
    pack.section(SectionKind::ProofCache).ok().map(|(b, _)| b)
}

/// spec 017 FR50: Lake's hashes of a module's part files, as its own pack records them (a package's
/// pack has none).
pub fn part_hashes(pack: &Pack) -> Option<Vec<(Part, u64)>> {
    let (bytes, _) = pack.section(SectionKind::PartHashes).ok()?;
    crate::records::parse_part_hashes(bytes).ok()
}

/// A section of opaque bytes (Lake's hashes of the module's part files) to add to a module pack.
pub fn part_hashes_section(bytes: Vec<u8>) -> Section {
    Section {
        kind: SectionKind::PartHashes,
        level: 0,
        rows: bytes.len() as u64,
        bytes,
    }
}

/// A section of opaque bytes (the proof-term cache) to add to a module pack.
pub fn proof_cache_section(bytes: Vec<u8>) -> Section {
    Section {
        kind: SectionKind::ProofCache,
        level: 0,
        rows: bytes.len() as u64,
        bytes,
    }
}

/// Whether the file at `path`, a module's `.ir` or `.ir.sig`, is a pack of its code ([`code_pack`]).
pub fn holds_code(path: &std::path::Path) -> bool {
    let mut head = [0u8; 16];
    std::fs::File::open(path)
        .and_then(|mut f| std::io::Read::read_exact(&mut f, &mut head))
        .is_ok_and(|()| crate::raw::is_code(&head))
}

/// spec 017 FR57: the bytes of the module part file at `path` (`X.olean`, `.olean.server`,
/// `.olean.private`, `.ir.sig` or `.ir`; `X.slean` names its pack's `.olean`) as Lean writes them,
/// when a pack holds it and the file system does not ([`part_at`]). Or the file at `path` is a pack itself, of a
/// module's code ([`code_pack`]). What a program compiled against slean's
/// runtime reads with `readModuleDataParts` from a pack-only build (slean's own processes build a
/// pack's objects from its rows instead); the bytes are made in memory, nothing is written.
pub fn held_part_file(path: &std::path::Path) -> Option<Vec<u8>> {
    held_part(path).map(|(bytes, _)| bytes)
}

/// [`held_part_file`], with the pack that holds it.
pub fn held_part(path: &std::path::Path) -> Option<(Vec<u8>, crate::raw::Key)> {
    if holds_code(path) {
        let code = crate::install::open(path).ok()?;
        return Some((module_files_of(&code, 0).ok()?.pop()?.1, code.key()));
    }
    let Some((held, pack, level)) = part_at(path) else {
        slean_base::logln!("held-parts", "{}: no pack holds it", path.display());
        return None;
    };
    let row = held.row();
    let found = match module_file_of(&pack, row, level) {
        Ok(f) => f,
        Err(e) => {
            slean_base::logln!(
                "held-parts",
                "{}: its pack's module row {row} gives no files: {e}",
                path.display()
            );
            return None;
        }
    };
    match &found {
        Some(b) => slean_base::logln!(
            "held-parts",
            "{}: from module row {row} of a pack ({} bytes)",
            path.display(),
            b.len()
        ),
        None => slean_base::logln!(
            "held-parts",
            "{}: its pack's module row {row} has no part of level {level}",
            path.display()
        ),
    }
    found.map(|bytes| (bytes, pack.key()))
}

/// The path of a module without an ending, and the level in a pack of the part file that `s` names (a module pack
/// `X.slean` stands for level 0).
fn part_stem(s: &str) -> Option<(&str, u8)> {
    let (stem, part) = Part::split(s)?;
    let level = match part {
        Part::Slean => 0,
        part => part.level()?,
    };
    Some((stem, level))
}

/// spec 017 FR45: the pack's file, when a pack holds the module part file at `path` and the file
/// system does not: what `pathExists`, a file's metadata and its real path answer for it. As the
/// packs are now, found as [`held_part_file`] finds them: a program that builds a package and looks
/// again sees the build, whatever its own import saw.
pub fn held_part_pack(path: &std::path::Path) -> Option<std::path::PathBuf> {
    let (held, pack, level) = part_file_at(path)?;
    let has = match &held {
        Held::Own(_) => part_infos(&pack).ok()?.iter().any(|p| p.level == level),
        Held::Package(_, row) => package_files(&pack)?.parts.contains(&(*row, level)),
    };
    has.then(|| held.path().to_path_buf())
}

/// The files that the package pack `pack` stands for, by the pack: a program may ask of each of a
/// package's 9,000 modules.
fn package_files(pack: &Pack) -> Option<std::sync::Arc<PackageFiles>> {
    type Known = Option<FxHashMap<crate::raw::Key, std::sync::Arc<PackageFiles>>>;
    static KNOWN: slean_base::sync::Mutex<Known> = slean_base::sync::Mutex::new(None);
    let known = || KNOWN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(files) = known().as_ref().and_then(|k| k.get(&pack.key())) {
        return Some(files.clone());
    }
    let infos = part_infos(pack).ok()?;
    let files = std::sync::Arc::new(PackageFiles {
        parts: infos.iter().map(|p| (p.module, p.level)).collect(),
        directories: slean_base::sync::OnceLock::new(),
    });
    known()
        .get_or_insert_with(FxHashMap::default)
        .insert(pack.key(), files.clone());
    Some(files)
}

/// The files that a package pack stands for ([`package_files`]).
struct PackageFiles {
    /// The parts that its modules have, each its module's row and its level.
    parts: slean_base::hash::table::FxHashSet<(u32, u8)>,
    /// What each directory has that they would lie in ([`directories_of`]).
    directories: slean_base::sync::OnceLock<Option<Directories>>,
}

/// The names of the files and of the directories in each directory, by its path from the one that the pack is in, `/`
/// between its parts.
type Directories = FxHashMap<String, std::collections::BTreeMap<String, bool>>;

/// The directories that the modules of `pack`, Lean's own library at `file`, would lie in if they were files, as stock Lean's
/// release has them: each module's parts and its `.ilean`, and the directory that the modules below a name are in.
fn directories_of(
    pack: &Pack,
    file: &std::path::Path,
    parts: &slean_base::hash::table::FxHashSet<(u32, u8)>,
) -> Option<Directories> {
    let mut all = Directories::default();
    let mut put = |path: &str| {
        // (each directory in the one above it, up to the first that is there)
        let mut path = path;
        let mut is_directory = false;
        loop {
            let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
            let new = !all.contains_key(dir);
            all.entry(dir.to_owned())
                .or_default()
                .insert(name.to_owned(), is_directory);
            if !new || dir.is_empty() {
                return;
            }
            path = dir;
            is_directory = true;
        }
    };
    for (row, module) in (0..).zip(module_names(pack).ok()?) {
        let stem = slean_base::modname::stem(&module);
        let levels = (0..).zip(Part::LEVELS);
        for (_, part) in levels.filter(|(level, _)| parts.contains(&(row, *level))) {
            put(&part.name(&stem));
        }
    }
    let dir = file.parent()?;
    for ilean in crate::ilean::held_in(file) {
        let below = ilean.strip_prefix(dir).ok()?;
        let names: Option<Vec<&str>> = below.iter().map(|name| name.to_str()).collect();
        put(&names?.join("/"));
    }
    Some(all)
}

/// spec 017 FR45: what's at a path in the directory of Lean's own library, whose modules are in one pack: there as
/// stock Lean's release has it, though it's no file and no directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InLibrary {
    /// One of a module's files.
    File,
    /// A directory, with the names of what's in it and whether each is a directory.
    Directory(Vec<(String, bool)>),
}

/// spec 017 FR45: what Lean's own library has at `path`, and the pack that it's in. That's asked for `lib/lean`, which a
/// toolchain is made with, and for no package's directory: what's built there is deleted by whoever lists it, too.
pub fn in_library(path: &std::path::Path) -> Option<(std::path::PathBuf, InLibrary)> {
    // (that's all that most paths cost that are asked for)
    if !path.iter().any(|name| name == "lean") {
        return None;
    }
    let mut above = path.ancestors().filter(|dir| dir.ends_with("lib/lean"));
    let (dir, here) = above.find_map(|dir| {
        let first = crate::held::packages(&crate::held::Now, dir).next()?.ok()?;
        first.is_lean_s_own().then_some((dir, first))
    })?;
    let below: Option<Vec<&str>> = path
        .strip_prefix(dir)
        .ok()?
        .iter()
        .map(|name| name.to_str())
        .collect();
    let below = below?.join("/");
    let files = package_files(&here.pack)?;
    let directories = files
        .directories
        .get_or_init(|| directories_of(&here.pack, &here.path, &files.parts));
    let directories = directories.as_ref()?;
    let is = match directories.get(&below) {
        Some(names) => {
            InLibrary::Directory(names.iter().map(|(name, is)| (name.clone(), *is)).collect())
        }
        None => {
            let (dir, name) = below.rsplit_once('/').unwrap_or(("", &below));
            directories
                .get(dir)?
                .contains_key(name)
                .then_some(InLibrary::File)?
        }
    };
    Some((here.path, is))
}

/// spec 017 FR45: what the `.hash` file beside the module part file at `path` holds in stock Lake's
/// build of the module, and the pack's file: the hash of a module Lake built, whose pack
/// has its trace. None for a module `lean -o M.slean` wrote by itself and for Lean's own library:
/// stock Lean writes no `.hash`, nor does its release have one.
pub fn held_hash_file(path: &std::path::Path) -> Option<(std::path::PathBuf, u64)> {
    let (held, pack, level) = part_file_at(path)?;
    let file = held.path();
    let mut hashes = part_hashes(&pack)?.into_iter();
    let lakes = crate::lake_traces::read_pack(file)
        .is_some_and(|records| records.keys().any(|k| k.ends_with(".trace")))
        || Part::Trace.beside(file).exists();
    if !lakes {
        return None;
    }
    hashes.find_map(|(p, h)| (p.level() == Some(level)).then(|| (file.to_path_buf(), h)))
}

/// The pack that the module is in whose part file `path` would be, and the part's level ([`crate::held`], nothing
/// decoded).
fn part_at(path: &std::path::Path) -> Option<(Held, std::sync::Arc<Pack>, u8)> {
    let (stem, level) = part_stem(path.to_str()?)?;
    let held = crate::held::module_at(stem.as_ref())?;
    let pack = crate::install::open(held.path()).ok()?;
    Some((held, pack, level))
}

/// [`part_at`] of a file a build under `SLEAN_PACK=0` has: a module's `.slean` is none.
fn part_file_at(path: &std::path::Path) -> Option<(Held, std::sync::Arc<Pack>, u8)> {
    (!Part::Slean.is(path)).then(|| part_at(path))?
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 003 FR18: a part whose constants are no range of the constant table (backwards, or
    /// past its end) is refused: its readers size the part's arrays by it.
    #[test]
    fn a_part_whose_constants_are_no_range_of_the_table_is_refused() {
        let pack_of = |consts: (u32, u32)| {
            let part = PartInfo {
                level: 0,
                version: 2,
                flags: 0,
                base_addr: 0,
                lean_version: slean_base::lean_release::VERSION.into(),
                githash: String::new(),
                is_module: false,
                imports: 0,
                entries: 0,
                extra: 0,
                consts,
                module: 0,
            };
            let bytes =
                crate::write::to_bytes(Profile::Module, "test", &[parts_section(&[part])]).0;
            Pack::of_bytes(bytes).unwrap()
        };
        assert_eq!(part_infos(&pack_of((0, 0))).unwrap().len(), 1);
        assert!(part_infos(&pack_of((1, 0))).is_err(), "backwards");
        assert!(
            part_infos(&pack_of((0, 1))).is_err(),
            "past a table of none"
        );
    }

    /// spec 017 FR74: a pack whose modules' parts are not those that a module has, in their order, doesn't open: a
    /// part twice, out of order or left out, a server or private part of what is no `module`, a level past the
    /// last, a part of no module.
    #[test]
    fn a_module_s_parts_are_those_a_module_has() {
        // (module row, level, whether in the module system)
        let read = |parts: &[(u32, u8, bool)]| {
            let part = |&(module, level, is_module): &(u32, u8, bool)| PartInfo {
                level,
                version: 2,
                flags: 0,
                base_addr: 0,
                lean_version: slean_base::lean_release::VERSION.into(),
                githash: String::new(),
                is_module,
                imports: 0,
                entries: 0,
                extra: 0,
                consts: (0, 0),
                module,
            };
            let parts: Vec<PartInfo> = parts.iter().map(part).collect();
            let rows = |n: usize| vec![0; n * MODULE_ROW_LEN];
            let modules = Section {
                kind: SectionKind::Module,
                level: 0,
                rows: 2,
                bytes: rows(2),
            };
            let index = crate::index::index_section(&[0; 24], &[], &[]).unwrap();
            let sections = [modules, index, parts_section(&parts)];
            let bytes = crate::write::to_bytes(Profile::Package, "test", &sections).0;
            Pack::of_bytes(bytes).is_ok()
        };
        let whole = [(0, 0, true), (0, 1, true), (0, 2, true)];
        assert!(read(&[(0, 0, false)]) && read(&whole));
        assert!(read(&[
            (0, 0, false),
            (0, 3, true),
            (0, 4, true),
            (1, 0, false)
        ]));
        assert!(!read(&whole[1..]) && !read(&whole[..2]) && !read(&whole[..1]));
        assert!(!read(&[whole[0], whole[2], whole[1]]), "out of order");
        assert!(!read(&[(0, 0, false), (0, 0, false)]), "twice");
        assert!(
            !read(&[(0, 0, false), (1, 0, false), (0, 0, false)]),
            "twice"
        );
        assert!(!read(&[(0, 0, false), (0, 1, false), (0, 2, false)]));
        assert!(!read(&[(0, 0, true), (0, 1, true), (0, 2, false)]));
        assert!(!read(&[(0, 4, true)]) && !read(&[(0, 3, true), (0, 4, true)]));
        assert!(!read(&[(1, 0, false), (0, 0, false)]) && !read(&[(2, 0, false)]));
        let ir = [whole[0], whole[1], whole[2], (0, 3, true), (0, 4, true)];
        assert!(read(&ir) && !read(&[&ir[..], &[(0, 5, true)]].concat()));
    }

    /// spec 017 FR46: a pack of a module's code is of one module, its first IR part or both, and holds no constant. No
    /// module is its code alone.
    #[test]
    fn code_alone_is_the_ir_parts_of_one_module() {
        let read = |profile, modules: usize, consts: usize, levels: &[u8]| {
            let part = |&level: &u8| PartInfo {
                level,
                version: 2,
                flags: 0,
                base_addr: 0,
                lean_version: slean_base::lean_release::VERSION.into(),
                githash: String::new(),
                is_module: true,
                imports: 0,
                entries: 0,
                extra: 0,
                consts: (0, 0),
                module: 0,
            };
            let rows = |kind, n: usize, row_len: usize| Section {
                kind,
                level: 0,
                rows: n as u64,
                bytes: vec![0; n * row_len],
            };
            let sections = [
                rows(SectionKind::Const, consts, CONST_ROW_LEN),
                rows(SectionKind::Module, modules, MODULE_ROW_LEN),
                parts_section(&levels.iter().map(part).collect::<Vec<_>>()),
            ];
            let bytes = crate::write::to_bytes(profile, "test", &sections).0;
            Pack::of_bytes(bytes).is_ok()
        };
        let code = Profile::Code;
        assert!(read(code, 1, 0, &[3]) && read(code, 1, 0, &[3, 4]));
        let others: [&[u8]; 7] = [&[], &[0], &[4], &[4, 3], &[3, 3], &[3, 4, 4], &[3, 4, 5]];
        assert!(others.iter().all(|levels| !read(code, 1, 0, levels)));
        assert!(!read(code, 0, 0, &[3]) && !read(code, 2, 0, &[3]) && !read(code, 1, 1, &[3]));
        assert!(!read(Profile::Module, 1, 0, &[3]) && !read(Profile::Package, 1, 0, &[3, 4]));
    }

    /// spec 017 FR51: out-of-bounds `NameId`, `ExprId`, `LevelId`, or `StrId` references inside a
    /// pack's constant rows, value rows, or id lists must be refused with an error, never panicking
    /// with an out-of-bounds store read.
    #[test]
    fn oob_term_ids_in_pack_rows_are_refused() {
        let build_pack = |const_name: u32, const_ty: u32, val_name: u32, extra_name: u32| -> Pack {
            let store = Store::new();
            let (n_ax, prop) = {
                let mut b = store.builder();
                let n = b.mk_name_str(NameId::ANONYMOUS, "Ax");
                let p = b.mk_sort(slean_term::LevelId::ZERO);
                b.give_back();
                (n, p)
            };
            let frozen = store.freeze();
            let mut values = ValueTable::default();
            let imports = values.intern(value_kind::ARRAY, 0, &[], &[]).unwrap();
            let entries = values
                .intern(value_kind::ARRAY, 0, &[Ref::Name(val_name)], &[])
                .unwrap();
            let mut lists = ListTable::new();
            let empty_lp = lists.intern(&[]).unwrap();
            let extra = lists.intern(&[extra_name]).unwrap();
            let mut decls = DeclTables::default();
            decls.consts.push(ConstRow {
                name: const_name,
                kind: const_kind::AXIOM,
                flags: 0,
                level: 0,
                level_params: empty_lp,
                ty: const_ty,
                value: NONE,
                extra: NONE,
                module: 0,
            });
            decls.modules.push(ModuleRow::default());
            let part = PartInfo {
                level: 0,
                version: 2,
                flags: 0,
                base_addr: 0x1000_0000,
                lean_version: slean_base::lean_release::VERSION.into(),
                githash: String::new(),
                is_module: false,
                imports,
                entries,
                extra,
                consts: (0, 1),
                module: 0,
            };
            let mut sections: Vec<Section> =
                crate::terms::sections(&frozen, frozen.counts(), &crate::tables::Most::PACK)
                    .unwrap();
            sections.extend(write::value_sections(&values).unwrap());
            sections.push(write::list_section(&lists));
            sections.extend(write::decl_sections(&decls));
            sections.push(parts_section(&[part]));
            let bytes = write::to_bytes(Profile::Module, "test", &sections).0;
            let _ = (n_ax, prop);
            Pack::of_bytes(bytes).unwrap()
        };

        // Valid baseline roundtrips cleanly.
        module_files(&build_pack(1, 0, 1, 1)).expect("baseline valid pack");
        // Out-of-bounds ConstRow.name, ConstRow.ty, ValueRefs Ref::Name, and extraConstNames list entry.
        assert!(module_files(&build_pack(999_999, 0, 1, 1)).is_err());
        assert!(module_files(&build_pack(1, 999_999, 1, 1)).is_err());
        assert!(module_files(&build_pack(1, 0, 999_999, 1)).is_err());
        assert!(module_files(&build_pack(1, 0, 1, 999_999)).is_err());
    }

    /// spec 017 FR71: a constant's number of 2^63 or more (a crafted file's) is an error: a boxed
    /// scalar would keep its low 63 bits.
    #[test]
    fn a_constant_s_number_past_63_bits_is_an_error() {
        let top = (1 << 63) - 1;
        assert_eq!(count(top).unwrap(), Ref::Scalar(top));
        assert_eq!(
            Ref::decode(count(top).unwrap().encode()),
            Some(Ref::Scalar(top))
        );
        assert!(matches!(count(top + 1), Err(Error::Unstorable(_))));
    }

    /// spec 017 FR50: a file of format 4 (v4.37) holds the prefix trees of its constants' and its
    /// extra names, which stock Lean's import takes to be there (`data.constTrie?.get!` panicked on
    /// a file without them): a node for each name and prefix, sorted by hash below its parent, whose
    /// values are the constants' own objects. An earlier format has none.
    #[test]
    fn files_of_format_4_hold_their_prefix_trees() {
        use slean_olean::image::{Image, Part, Ptr};
        let file = |version: u8| -> Vec<u8> {
            let store = Store::new();
            let (names, extra_name, prop) = {
                let mut b = store.builder();
                let a = b.mk_name_str(NameId::ANONYMOUS, "A");
                let ab = b.mk_name_str(a, "b");
                let ac = b.mk_name_str(a, "c");
                let acd = b.mk_name_num(ac, 7);
                let e = b.mk_name_str(ab, "_cstage1");
                let p = b.mk_sort(slean_term::LevelId::ZERO);
                b.give_back();
                ([ab, acd, a], e, p)
            };
            let frozen = store.freeze();
            let mut values = ValueTable::default();
            let none = values.intern(value_kind::ARRAY, 0, &[], &[]).unwrap();
            let mut lists = ListTable::new();
            let empty = lists.intern(&[]).unwrap();
            let extra = lists.intern(&[extra_name.0]).unwrap();
            let mut decls = DeclTables::default();
            for n in names {
                decls.consts.push(ConstRow {
                    name: n.0,
                    kind: const_kind::AXIOM,
                    flags: 0,
                    level: 0,
                    level_params: empty,
                    ty: prop.0,
                    value: NONE,
                    extra: NONE,
                    module: 0,
                });
            }
            decls.modules.push(ModuleRow::default());
            let part = PartInfo {
                level: 0,
                version,
                flags: slean_olean::header::FLAG_GMP,
                base_addr: 0x1000_0000,
                lean_version: "4.37.0".into(),
                githash: slean_base::lean_release::GITHASH.into(),
                is_module: false,
                imports: none,
                entries: none,
                extra,
                consts: (0, 3),
                module: 0,
            };
            let mut sections =
                crate::terms::sections(&frozen, frozen.counts(), &Most::PACK).unwrap();
            sections.extend(write::value_sections(&values).unwrap());
            sections.push(write::list_section(&lists));
            sections.extend(write::decl_sections(&decls));
            sections.push(parts_section(&[part]));
            let bytes = write::to_bytes(Profile::Module, "test", &sections).0;
            let pack = Pack::open(std::sync::Arc::new(bytes)).unwrap();
            module_files(&pack).unwrap().remove(0).1
        };
        let image =
            |b: Vec<u8>| Image::from_parts(vec![Part::from_vec("m".into(), b).unwrap()]).unwrap();
        // The tree below `p`: `name=value (children)`, the value the index of the constant whose
        // object it is (`()` for `Unit`).
        fn show(img: &Image, consts: &[Ptr], p: Ptr) -> String {
            let o = img.obj(p).unwrap();
            let f: Vec<Ptr> = o.fields().collect();
            let (val, kids) = match o.tag() {
                0 => (Some(f[1]), None),
                1 => (None, Some(f[1])),
                2 => (Some(f[1]), Some(f[2])),
                t => panic!("a ConstTrie's constructor {t}"),
            };
            let mut s = if f[0].is_scalar() {
                "_".into()
            } else {
                img.name_string(f[0]).unwrap()
            };
            if let Some(v) = val {
                s += &match consts.iter().position(|&c| c == v) {
                    Some(i) => format!("={i}"),
                    None => {
                        assert_eq!(v.unbox(), Some(0), "a value of its own");
                        "=()".into()
                    }
                };
            }
            if let Some(k) = kids {
                let mut c: Vec<String> = img
                    .array(k)
                    .unwrap()
                    .map(|c| show(img, consts, c))
                    .collect();
                c.sort();
                s += &format!("({})", c.join(" "));
            }
            s
        }
        // (a file of an earlier format is read here as one of this Lean's, but for its fields)
        let img = image(file(4));
        let root = img.obj(img.root()).unwrap();
        assert_eq!(root.num_objs(), 7);
        let consts: Vec<Ptr> = img.array(root.field(2).unwrap()).unwrap().collect();
        let tree = |i: usize| {
            let some = img.obj(root.field(i).unwrap()).unwrap();
            assert_eq!((some.tag(), some.num_objs()), (1, 1), "some tree");
            show(&img, &consts, some.field(0).unwrap())
        };
        assert_eq!(tree(5), "_(A=2(A.b=0 A.c(A.c.7=1)))");
        assert_eq!(tree(6), "_(A(A.b(A.b._cstage1=())))");
        // `findChildIdx?` searches a node's children by their names' hashes: in order.
        let a = img
            .obj(
                img.array(
                    img.obj(img.obj(root.field(5).unwrap()).unwrap().field(0).unwrap())
                        .unwrap()
                        .field(1)
                        .unwrap(),
                )
                .unwrap()
                .next()
                .unwrap(),
            )
            .unwrap();
        let hashes: Vec<u64> = img
            .array(a.field(2).unwrap())
            .unwrap()
            .map(|c| {
                let key = img.obj(c).unwrap().field(0).unwrap();
                img.obj(key).unwrap().scalar_u64(0).unwrap()
            })
            .collect();
        assert_eq!(hashes.len(), 2);
        assert!(hashes[0] < hashes[1], "sorted by hash");
    }
}
