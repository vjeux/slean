//! Parsing one NDJSON line into a record that still refers to export ids.

#![forbid(unsafe_code)]

use slean_base::json::{JResult, P};
use slean_base::names::Part;
use slean_term::BinderInfo;
use slean_term::decl::{
    AxiomVal, ConstantInfo, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal,
    ExportDecl, InductiveFlags, InductiveVal, OpaqueVal, QuotKind, QuotVal, RecursorRule,
    RecursorVal, ReducibilityHints, TheoremVal,
};

/// A range of bytes in a chunk's text arena.
#[derive(Clone, Copy, Debug)]
pub struct Span {
    pub start: u32,
    pub len: u32,
}

/// A range of a chunk's number arena.
#[derive(Clone, Copy, Debug)]
pub struct NumSpan {
    pub start: u32,
    pub len: u32,
}

/// The last part of a name, as its line has it.
#[derive(Clone, Copy, Debug)]
pub enum Comp {
    Str(Text),
    Num(u64),
    /// The digits of a number from 2^64 on.
    Big(Text),
}

impl Comp {
    /// `part`, whose text `keep` keeps.
    #[inline(always)]
    pub fn of(part: Part<'_>, keep: impl FnOnce(&str) -> Text) -> Comp {
        match part {
            Part::Str(s) => Comp::Str(keep(s)),
            Part::Num(n) => Comp::Num(n),
            Part::Big(digits) => Comp::Big(keep(digits)),
            Part::NoText(_) => unreachable!("an export is a text"),
        }
    }

    /// The same with the id that `intern` gives its text.
    pub fn interned(self, ar: &Arenas, intern: impl FnOnce(&str) -> u32) -> Comp {
        let id = |text| match text {
            Text::At(span) => Text::Id(intern(ar.str(span))),
            id => id,
        };
        match self {
            Comp::Str(s) => Comp::Str(id(s)),
            Comp::Big(digits) => Comp::Big(id(digits)),
            number => number,
        }
    }
}

/// A text of a [`Comp`].
#[derive(Clone, Copy, Debug)]
pub enum Text {
    /// In the chunk's arena.
    At(Span),
    /// Interned by its consumer already, whose id for it this is (the fast path of the reader interns the texts of names as
    /// it parses them).
    Id(u32),
}

#[derive(Clone, Copy, Debug)]
pub enum LRec {
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u64),
}

#[derive(Clone, Copy, Debug)]
pub enum ERec {
    BVar(u64),
    Sort(u64),
    Const(u64, NumSpan),
    App(u64, u64),
    Lam(u64, u64, u64, BinderInfo),
    Pi(u64, u64, u64, BinderInfo),
    Let(u64, u64, u64, u64, bool),
    Proj(u64, u64, u64),
    NatSmall(u64),
    NatBig(Span),
    Str(Span),
    /// The digits of a byte array ([`slean_term::bytes_of_hex`]).
    Bytes(Span),
    MData(u64),
}

/// A declaration as its line has it: its names and terms are the numbers that the file gives them, its counts are of
/// 64 bits.
pub type DRec = ExportDecl<u64, u64, u64>;

#[derive(Clone, Debug, Default)]
pub struct MetaRec {
    pub exporter_name: String,
    pub exporter_version: String,
    pub format_version: String,
    pub lean_version: String,
    pub lean_githash: String,
}

#[derive(Debug)]
pub enum Rec {
    Name {
        id: u64,
        pre: u64,
        comp: Comp,
    },
    Level {
        id: u64,
        l: LRec,
    },
    Expr {
        id: u64,
        e: ERec,
    },
    Decl(Box<DRec>),
    /// A theorem or a definition read by the declaration fast path.
    FastDecl(FastDecl),
    Meta(Box<MetaRec>),
}

/// A theorem's or a definition's record as the declaration fast path reads it
/// ([`crate::ndjson::fast::decl_line`]): its lists in the chunk's arenas ([`Arenas::nums`]), so
/// that reading one allocates nothing (Mathlib's export has 712 K).
#[derive(Clone, Copy, Debug)]
pub struct FastDecl {
    pub name: u64,
    pub lps: NumSpan,
    pub ty: u64,
    pub value: u64,
    pub all: NumSpan,
    /// A definition's hints and safety; `None` for a theorem.
    pub def: Option<(ReducibilityHints, DefinitionSafety)>,
}

impl FastDecl {
    /// The record the general parser gives for the same line.
    pub fn drec(&self, ar: &Arenas) -> DRec {
        let cval = ConstantVal {
            name: self.name,
            level_params: ar.nums(self.lps).to_vec(),
            ty: self.ty,
        };
        let (value, all) = (self.value, ar.nums(self.all).to_vec());
        DRec::Constant(match self.def {
            Some((hints, safety)) => ConstantInfo::Defn(DefinitionVal {
                cval,
                value,
                hints,
                safety,
                all,
            }),
            None => ConstantInfo::Thm(TheoremVal { cval, value, all }),
        })
    }
}

/// A record of the kinds the fast path parses ([`crate::ndjson::fast`]): no heap data, so moving one
/// is a copy and dropping one costs nothing (the reader handles one per line of an export).
#[derive(Clone, Copy, Debug)]
pub enum FastRec {
    Name { id: u64, pre: u64, comp: Comp },
    Level { id: u64, l: LRec },
    Expr { id: u64, e: ERec },
}

impl From<FastRec> for Rec {
    #[inline]
    fn from(r: FastRec) -> Rec {
        match r {
            FastRec::Name { id, pre, comp } => Rec::Name { id, pre, comp },
            FastRec::Level { id, l } => Rec::Level { id, l },
            FastRec::Expr { id, e } => Rec::Expr { id, e },
        }
    }
}

/// The arenas a chunk's records point into.
#[derive(Default)]
pub struct Arenas {
    pub text: String,
    pub nums: Vec<u64>,
}

impl Arenas {
    fn push_str(&mut self, s: &str) -> Span {
        let start = self.text.len() as u32;
        self.text.push_str(s);
        Span {
            start,
            len: s.len() as u32,
        }
    }

    #[inline]
    pub fn str(&self, s: Span) -> &str {
        &self.text[s.start as usize..(s.start + s.len) as usize]
    }

    #[inline]
    pub fn nums(&self, s: NumSpan) -> &[u64] {
        &self.nums[s.start as usize..(s.start + s.len) as usize]
    }

    #[inline]
    pub fn nums_mut(&mut self, s: NumSpan) -> &mut [u64] {
        &mut self.nums[s.start as usize..(s.start + s.len) as usize]
    }
}

enum Body {
    Name(u64, Comp),
    Level(LRec),
    Expr(ERec),
    Decl(Box<DRec>),
    Meta(Box<MetaRec>),
}

fn binder_info(p: &mut P<'_>) -> JResult<BinderInfo> {
    let s = p.string()?;
    Ok(match &*s {
        "default" => BinderInfo::Default,
        "implicit" => BinderInfo::Implicit,
        "strictImplicit" => BinderInfo::StrictImplicit,
        "instImplicit" => BinderInfo::InstImplicit,
        _ => return p.err(format!("unknown binder info {s:?}")),
    })
}

fn pair(p: &mut P<'_>) -> JResult<(u64, u64)> {
    let mut a = p.arr()?;
    if !a.next(p)? {
        return p.err("expected two elements");
    }
    let x = p.u64()?;
    if !a.next(p)? {
        return p.err("expected two elements");
    }
    let y = p.u64()?;
    if a.next(p)? {
        return p.err("expected two elements");
    }
    Ok((x, y))
}

fn need<T>(p: &P<'_>, v: Option<T>, what: &str) -> JResult<T> {
    match v {
        Some(v) => Ok(v),
        None => p.err(format!("missing field {what}")),
    }
}

fn u64_list(p: &mut P<'_>) -> JResult<Vec<u64>> {
    // An empty list allocates nothing; the others (level parameters, a block's names: a few
    // ids) get room for four at once rather than growing one id at a time.
    let mut v = if p.peek_after(b'[') == Some(b']') {
        Vec::new()
    } else {
        Vec::with_capacity(4)
    };
    p.u64_array(&mut v)?;
    Ok(v)
}

fn binder(p: &mut P<'_>, lam: bool) -> JResult<ERec> {
    let (mut name, mut ty, mut body, mut bi) = (None, None, None, None);
    let mut o = p.obj()?;
    while let Some(k) = o.next_key(p)? {
        match &*k {
            "name" => name = Some(p.u64()?),
            "type" => ty = Some(p.u64()?),
            "body" => body = Some(p.u64()?),
            "binderInfo" => bi = Some(binder_info(p)?),
            _ => return p.err(format!("unknown binder field {k:?}")),
        }
    }
    let (n, t, b, i) = (
        need(p, name, "name")?,
        need(p, ty, "type")?,
        need(p, body, "body")?,
        need(p, bi, "binderInfo")?,
    );
    Ok(if lam {
        ERec::Lam(n, t, b, i)
    } else {
        ERec::Pi(n, t, b, i)
    })
}

/// The fields shared by every declaration kind, collected in any order.
#[derive(Default)]
struct DeclFields {
    name: Option<u64>,
    lps: Option<Vec<u64>>,
    ty: Option<u64>,
    value: Option<u64>,
    is_unsafe: Option<bool>,
    all: Option<Vec<u64>>,
    hints: Option<ReducibilityHints>,
    safety: Option<DefinitionSafety>,
    kind: Option<QuotKind>,
    induct: Option<u64>,
    cidx: Option<u64>,
    num_params: Option<u64>,
    num_indices: Option<u64>,
    num_fields: Option<u64>,
    num_motives: Option<u64>,
    num_minors: Option<u64>,
    num_nested: Option<u64>,
    ctors: Option<Vec<u64>>,
    rules: Option<Vec<RecursorRule<u64, u64, u64>>>,
    k: Option<bool>,
    is_rec: Option<bool>,
    /// Those of [`InductiveFlags::NAMES`].
    flags: [Option<bool>; 5],
}

impl DeclFields {
    fn cval(&mut self, p: &P<'_>) -> JResult<ConstantVal<u64, u64>> {
        Ok(ConstantVal {
            name: need(p, self.name, "name")?,
            level_params: need(p, self.lps.take(), "levelParams")?,
            ty: need(p, self.ty, "type")?,
        })
    }
}

fn hints(p: &mut P<'_>) -> JResult<ReducibilityHints> {
    if p.peek() == b'"' {
        let s = p.string()?;
        return Ok(match &*s {
            "opaque" => ReducibilityHints::Opaque,
            "abbrev" => ReducibilityHints::Abbrev,
            _ => return p.err(format!("unknown hints {s:?}")),
        });
    }
    let mut o = p.obj()?;
    let mut h = None;
    while let Some(k) = o.next_key(p)? {
        match &*k {
            "regular" => {
                // The height modulo 2^32, as Lean's reader takes it (`LeanExport/Parse.lean`'s
                // `parseDefnInfo`: `.regular level.toUInt32`), from any number of digits.
                let v = p.digits()?.bytes().fold(0u32, |v, c| {
                    v.wrapping_mul(10).wrapping_add(u32::from(c - b'0'))
                });
                h = Some(ReducibilityHints::Regular(v));
            }
            _ => return p.err(format!("unknown hints field {k:?}")),
        }
    }
    need(p, h, "regular")
}

fn rules(p: &mut P<'_>) -> JResult<Vec<RecursorRule<u64, u64, u64>>> {
    let mut out = Vec::new();
    let mut a = p.arr()?;
    while a.next(p)? {
        let (mut ctor, mut nfields, mut rhs) = (None, None, None);
        let mut o = p.obj()?;
        while let Some(k) = o.next_key(p)? {
            match &*k {
                "ctor" => ctor = Some(p.u64()?),
                "nfields" => nfields = Some(p.u64()?),
                "rhs" => rhs = Some(p.u64()?),
                _ => return p.err(format!("unknown rule field {k:?}")),
            }
        }
        out.push(RecursorRule {
            ctor: need(p, ctor, "ctor")?,
            nfields: need(p, nfields, "nfields")?,
            rhs: need(p, rhs, "rhs")?,
        });
    }
    Ok(out)
}

fn decl_fields(p: &mut P<'_>) -> JResult<DeclFields> {
    let mut f = DeclFields::default();
    let mut o = p.obj()?;
    while let Some(k) = o.next_key(p)? {
        match &*k {
            "name" => f.name = Some(p.u64()?),
            "levelParams" => f.lps = Some(u64_list(p)?),
            "type" => f.ty = Some(p.u64()?),
            "value" => f.value = Some(p.u64()?),
            "isUnsafe" => f.is_unsafe = Some(p.bool()?),
            "all" => f.all = Some(u64_list(p)?),
            "hints" => f.hints = Some(hints(p)?),
            "safety" => {
                let s = p.string()?;
                f.safety = Some(match &*s {
                    "safe" => DefinitionSafety::Safe,
                    "unsafe" => DefinitionSafety::Unsafe,
                    "partial" => DefinitionSafety::Partial,
                    _ => return p.err(format!("unknown safety {s:?}")),
                });
            }
            "kind" => {
                let s = p.string()?;
                f.kind = Some(match &*s {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    _ => return p.err(format!("unknown quotient kind {s:?}")),
                });
            }
            "induct" => f.induct = Some(p.u64()?),
            "cidx" => f.cidx = Some(p.u64()?),
            "numParams" => f.num_params = Some(p.u64()?),
            "numIndices" => f.num_indices = Some(p.u64()?),
            "numFields" => f.num_fields = Some(p.u64()?),
            "numMotives" => f.num_motives = Some(p.u64()?),
            "numMinors" => f.num_minors = Some(p.u64()?),
            "numNested" => f.num_nested = Some(p.u64()?),
            "ctors" => f.ctors = Some(u64_list(p)?),
            "rules" => f.rules = Some(rules(p)?),
            "k" => f.k = Some(p.bool()?),
            "isRec" => f.is_rec = Some(p.bool()?),
            // (of a format before 3.2.0: the type is refused for the flags it lacks)
            "isReflexive" => drop(p.bool()?),
            _ => match InductiveFlags::NAMES.iter().position(|name| *name == k) {
                Some(i) => f.flags[i] = Some(p.bool()?),
                None => return p.err(format!("unknown declaration field {k:?}")),
            },
        }
    }
    Ok(f)
}

/// What's wrong with an inductive type that has none of Lean 4.38's flags, as the export's formats before 3.2.0 have it ([`crate::ndjson::ExportError::older`]).
pub const FLAGS_MISSING: &str = "an inductive type without Lean 4.38's flags";

fn decl(p: &mut P<'_>, kind: &str) -> JResult<DRec> {
    if kind == "inductive" {
        let (mut types, mut ctors, mut recs) = (None, None, None);
        let mut o = p.obj()?;
        while let Some(k) = o.next_key(p)? {
            match &*k {
                "types" => {
                    let mut v = Vec::new();
                    let mut a = p.arr()?;
                    while a.next(p)? {
                        let mut f = decl_fields(p)?;
                        let mut flags = [false; 5];
                        for (i, name) in InductiveFlags::NAMES.into_iter().enumerate() {
                            // (an older format's has none of them)
                            if f.flags == [None; 5] {
                                return p.err(FLAGS_MISSING);
                            }
                            flags[i] = need(p, f.flags[i], name)?;
                        }
                        v.push(InductiveVal {
                            cval: f.cval(p)?,
                            num_params: need(p, f.num_params, "numParams")?,
                            num_indices: need(p, f.num_indices, "numIndices")?,
                            all: need(p, f.all.take(), "all")?,
                            ctors: need(p, f.ctors.take(), "ctors")?,
                            num_nested: need(p, f.num_nested, "numNested")?,
                            is_rec: need(p, f.is_rec, "isRec")?,
                            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
                            flags: InductiveFlags::of(flags),
                        });
                    }
                    types = Some(v);
                }
                "ctors" => {
                    let mut v = Vec::new();
                    let mut a = p.arr()?;
                    while a.next(p)? {
                        let mut f = decl_fields(p)?;
                        v.push(ConstructorVal {
                            cval: f.cval(p)?,
                            induct: need(p, f.induct, "induct")?,
                            cidx: need(p, f.cidx, "cidx")?,
                            num_params: need(p, f.num_params, "numParams")?,
                            num_fields: need(p, f.num_fields, "numFields")?,
                            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
                        });
                    }
                    ctors = Some(v);
                }
                "recs" => {
                    let mut v = Vec::new();
                    let mut a = p.arr()?;
                    while a.next(p)? {
                        let mut f = decl_fields(p)?;
                        v.push(RecursorVal {
                            cval: f.cval(p)?,
                            all: need(p, f.all.take(), "all")?,
                            num_params: need(p, f.num_params, "numParams")?,
                            num_indices: need(p, f.num_indices, "numIndices")?,
                            num_motives: need(p, f.num_motives, "numMotives")?,
                            num_minors: need(p, f.num_minors, "numMinors")?,
                            rules: need(p, f.rules.take(), "rules")?,
                            k: need(p, f.k, "k")?,
                            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
                        });
                    }
                    recs = Some(v);
                }
                _ => return p.err(format!("unknown inductive field {k:?}")),
            }
        }
        return Ok(DRec::Inductive {
            types: need(p, types, "types")?,
            ctors: need(p, ctors, "ctors")?,
            recs: need(p, recs, "recs")?,
        });
    }
    let mut f = decl_fields(p)?;
    let cval = f.cval(p)?;
    Ok(DRec::Constant(match kind {
        "axiom" => ConstantInfo::Axiom(AxiomVal {
            cval,
            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
        }),
        "def" => ConstantInfo::Defn(DefinitionVal {
            cval,
            value: need(p, f.value, "value")?,
            hints: need(p, f.hints, "hints")?,
            safety: need(p, f.safety, "safety")?,
            all: need(p, f.all.take(), "all")?,
        }),
        "thm" => ConstantInfo::Thm(TheoremVal {
            cval,
            value: need(p, f.value, "value")?,
            all: need(p, f.all.take(), "all")?,
        }),
        "opaque" => ConstantInfo::Opaque(OpaqueVal {
            cval,
            value: need(p, f.value, "value")?,
            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
            all: need(p, f.all.take(), "all")?,
        }),
        "quot" => ConstantInfo::Quot(QuotVal {
            cval,
            kind: need(p, f.kind, "kind")?,
        }),
        _ => return p.err(format!("unknown declaration kind {kind:?}")),
    }))
}

fn meta(p: &mut P<'_>) -> JResult<MetaRec> {
    let mut m = MetaRec::default();
    let mut o = p.obj()?;
    while let Some(k) = o.next_key(p)? {
        match &*k {
            "exporter" | "lean" | "format" => {
                let section = k.into_owned();
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(p)? {
                    let v = if p.peek() == b'"' {
                        p.string()?.into_owned()
                    } else {
                        p.skip()?;
                        String::new()
                    };
                    match (section.as_str(), &*k2) {
                        ("exporter", "name") => m.exporter_name = v,
                        ("exporter", "version") => m.exporter_version = v,
                        ("format", "version") => m.format_version = v,
                        ("lean", "version") => m.lean_version = v,
                        ("lean", "githash") => m.lean_githash = v,
                        _ => {}
                    }
                }
            }
            _ => p.skip()?,
        }
    }
    Ok(m)
}

/// Parses one line. Strings and level lists go to `ar`.
pub fn parse_line(line: &[u8], ar: &mut Arenas) -> JResult<Rec> {
    let mut p = P::of_export(line);
    let (mut in_id, mut il_id, mut ie_id) = (None, None, None);
    let mut body: Option<Body> = None;
    let mut o = p.obj()?;
    while let Some(k) = o.next_key(&mut p)? {
        let b = match &*k {
            "in" => {
                in_id = Some(p.u64()?);
                continue;
            }
            "il" => {
                il_id = Some(p.u64()?);
                continue;
            }
            "ie" => {
                ie_id = Some(p.u64()?);
                continue;
            }
            "str" | "num" => {
                let num = &*k == "num";
                let (mut pre, mut comp) = (None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "pre" => pre = Some(p.u64()?),
                        "str" if !num => {
                            let s = p.string()?;
                            comp = Some(Comp::Str(Text::At(ar.push_str(&s))));
                        }
                        "i" if num => {
                            let n = Part::of(p.digits()?);
                            comp = Some(Comp::of(n, |digits| Text::At(ar.push_str(digits))));
                        }
                        _ => return p.err(format!("unknown name field {k2:?}")),
                    }
                }
                Body::Name(need(&p, pre, "pre")?, need(&p, comp, "str/i")?)
            }
            "succ" => Body::Level(LRec::Succ(p.u64()?)),
            "max" => {
                let (a, b) = pair(&mut p)?;
                Body::Level(LRec::Max(a, b))
            }
            "imax" => {
                let (a, b) = pair(&mut p)?;
                Body::Level(LRec::IMax(a, b))
            }
            "param" => Body::Level(LRec::Param(p.u64()?)),
            "bvar" => Body::Expr(ERec::BVar(p.u64()?)),
            "sort" => Body::Expr(ERec::Sort(p.u64()?)),
            "const" => {
                let (mut name, mut us) = (None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "name" => name = Some(p.u64()?),
                        "us" => {
                            let start = ar.nums.len() as u32;
                            p.u64_array(&mut ar.nums)?;
                            us = Some(NumSpan {
                                start,
                                len: ar.nums.len() as u32 - start,
                            });
                        }
                        _ => return p.err(format!("unknown const field {k2:?}")),
                    }
                }
                Body::Expr(ERec::Const(need(&p, name, "name")?, need(&p, us, "us")?))
            }
            "app" => {
                let (mut f, mut a) = (None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "fn" => f = Some(p.u64()?),
                        "arg" => a = Some(p.u64()?),
                        _ => return p.err(format!("unknown app field {k2:?}")),
                    }
                }
                Body::Expr(ERec::App(need(&p, f, "fn")?, need(&p, a, "arg")?))
            }
            "lam" => Body::Expr(binder(&mut p, true)?),
            "forallE" => Body::Expr(binder(&mut p, false)?),
            "letE" => {
                let (mut name, mut ty, mut val, mut b, mut nd) = (None, None, None, None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "name" => name = Some(p.u64()?),
                        "type" => ty = Some(p.u64()?),
                        "value" => val = Some(p.u64()?),
                        "body" => b = Some(p.u64()?),
                        "nondep" => nd = Some(p.bool()?),
                        _ => return p.err(format!("unknown letE field {k2:?}")),
                    }
                }
                Body::Expr(ERec::Let(
                    need(&p, name, "name")?,
                    need(&p, ty, "type")?,
                    need(&p, val, "value")?,
                    need(&p, b, "body")?,
                    need(&p, nd, "nondep")?,
                ))
            }
            "proj" => {
                let (mut s, mut i, mut e) = (None, None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "typeName" => s = Some(p.u64()?),
                        "idx" => i = Some(p.u64()?),
                        "struct" => e = Some(p.u64()?),
                        _ => return p.err(format!("unknown proj field {k2:?}")),
                    }
                }
                Body::Expr(ERec::Proj(
                    need(&p, s, "typeName")?,
                    need(&p, i, "idx")?,
                    need(&p, e, "struct")?,
                ))
            }
            "natVal" => {
                let digits = p.string()?;
                if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
                    return p.err("natVal is not a decimal number");
                }
                let trimmed = digits.trim_start_matches('0');
                if trimmed.len() <= 19 {
                    Body::Expr(ERec::NatSmall(trimmed.parse::<u64>().unwrap_or(0)))
                } else {
                    match trimmed.parse::<u64>() {
                        Ok(v) => Body::Expr(ERec::NatSmall(v)),
                        Err(_) => Body::Expr(ERec::NatBig(ar.push_str(trimmed))),
                    }
                }
            }
            "strVal" => {
                let s = p.string()?;
                Body::Expr(ERec::Str(ar.push_str(&s)))
            }
            "byteArrayVal" => {
                let digits = p.string()?;
                if slean_term::bytes_of_hex(&digits).is_none() {
                    return p.err("byteArrayVal is not pairs of lowercase hexadecimal digits");
                }
                Body::Expr(ERec::Bytes(ar.push_str(&digits)))
            }
            "mdata" => {
                let (mut e, mut data) = (None, None);
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "expr" => e = Some(p.u64()?),
                        "data" if p.peek() != b'{' => {
                            return p.err("mdata's data is not an object");
                        }
                        "data" => data = Some(p.skip()?),
                        _ => p.skip()?,
                    }
                }
                need(&p, data, "data")?;
                Body::Expr(ERec::MData(need(&p, e, "expr")?))
            }
            "axiom" | "def" | "thm" | "opaque" | "quot" | "inductive" => {
                let kind = k.into_owned();
                Body::Decl(Box::new(decl(&mut p, &kind)?))
            }
            "meta" => Body::Meta(Box::new(meta(&mut p)?)),
            _ => return p.err(format!("unknown record field {k:?}")),
        };
        if body.is_some() {
            return p.err("more than one record in a line");
        }
        body = Some(b);
    }
    if !p.at_end() {
        return p.err("trailing characters after the record");
    }
    let Some(body) = body else {
        return p.err("empty record");
    };
    let ids = [in_id.is_some(), il_id.is_some(), ie_id.is_some()];
    let check = |want: usize| -> JResult<()> {
        for (i, &present) in ids.iter().enumerate() {
            if present != (i == want) {
                return p.err("record id does not match its kind");
            }
        }
        Ok(())
    };
    Ok(match body {
        Body::Name(pre, comp) => {
            check(0)?;
            Rec::Name {
                id: in_id.unwrap_or(0),
                pre,
                comp,
            }
        }
        Body::Level(l) => {
            check(1)?;
            Rec::Level {
                id: il_id.unwrap_or(0),
                l,
            }
        }
        Body::Expr(e) => {
            check(2)?;
            Rec::Expr {
                id: ie_id.unwrap_or(0),
                e,
            }
        }
        Body::Decl(d) => {
            check(usize::MAX)?;
            Rec::Decl(d)
        }
        Body::Meta(m) => {
            check(usize::MAX)?;
            Rec::Meta(m)
        }
    })
}
