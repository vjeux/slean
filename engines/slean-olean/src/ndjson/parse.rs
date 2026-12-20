//! Parsing one NDJSON line into a record that still refers to export ids.

#![forbid(unsafe_code)]

use crate::ndjson::BinderInfo;
use crate::ndjson::json::{JResult, P};
use crate::ndjson::{DefinitionSafety, QuotKind, ReducibilityHints};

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

#[derive(Clone, Copy, Debug)]
pub enum Comp {
    Str(Span),
    /// A string component its consumer already interned: the consumer's id for it (the fast
    /// path of the reader interns the strings of names as it parses them).
    Sid(u32),
    Num(u64),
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
    ByteArray(Span),
    MData(u64),
}

#[derive(Clone, Debug)]
pub struct CVal {
    pub name: u64,
    pub lps: Vec<u64>,
    pub ty: u64,
}

#[derive(Clone, Debug)]
pub struct IndRec {
    pub cval: CVal,
    pub num_params: u64,
    pub num_indices: u64,
    pub all: Vec<u64>,
    pub ctors: Vec<u64>,
    pub num_nested: u64,
    pub is_rec: bool,
    pub is_unsafe: bool,
    pub is_impredicative: bool,
    pub is_k: bool,
    pub has_projections: bool,
    pub has_eta: bool,
    pub has_large_elim: bool,
}

#[derive(Clone, Debug)]
pub struct CtorRec {
    pub cval: CVal,
    pub induct: u64,
    pub cidx: u64,
    pub num_params: u64,
    pub num_fields: u64,
    pub is_unsafe: bool,
}

#[derive(Clone, Debug)]
pub struct RuleRec {
    pub ctor: u64,
    pub nfields: u64,
    pub rhs: u64,
}

#[derive(Clone, Debug)]
pub struct RecRec {
    pub cval: CVal,
    pub all: Vec<u64>,
    pub num_params: u64,
    pub num_indices: u64,
    pub num_motives: u64,
    pub num_minors: u64,
    pub rules: Vec<RuleRec>,
    pub k: bool,
    pub is_unsafe: bool,
}

#[derive(Clone, Debug)]
pub enum DRec {
    Axiom {
        cval: CVal,
        is_unsafe: bool,
    },
    Def {
        cval: CVal,
        value: u64,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
        all: Vec<u64>,
    },
    Thm {
        cval: CVal,
        value: u64,
        all: Vec<u64>,
    },
    Opaque {
        cval: CVal,
        value: u64,
        is_unsafe: bool,
        all: Vec<u64>,
    },
    Quot {
        cval: CVal,
        kind: QuotKind,
    },
    Inductive {
        types: Vec<IndRec>,
        ctors: Vec<CtorRec>,
        recs: Vec<RecRec>,
    },
}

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
        let cval = CVal {
            name: self.name,
            lps: ar.nums(self.lps).to_vec(),
            ty: self.ty,
        };
        let all = ar.nums(self.all).to_vec();
        match self.def {
            Some((hints, safety)) => DRec::Def {
                cval,
                value: self.value,
                hints,
                safety,
                all,
            },
            None => DRec::Thm {
                cval,
                value: self.value,
                all,
            },
        }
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

/// spec 014 FR27: why an inductive type record without Lean 4.38's five flags is not read (an
/// older lean4export format's, which slean-kcheck declines).
pub const FLAGS_MISSING: &str = "an inductive type without Lean 4.38's flags (isImpredicative, isK, hasProjections, hasEta, hasLargeElim)";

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
    rules: Option<Vec<RuleRec>>,
    k: Option<bool>,
    is_rec: Option<bool>,
    is_reflexive: Option<bool>,
    /// Lean 4.38's `isImpredicative`, `isK`, `hasProjections`, `hasEta`, `hasLargeElim`.
    flags: [Option<bool>; 5],
}

impl DeclFields {
    fn cval(&mut self, p: &P<'_>) -> JResult<CVal> {
        Ok(CVal {
            name: need(p, self.name, "name")?,
            lps: need(p, self.lps.take(), "levelParams")?,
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

fn rules(p: &mut P<'_>) -> JResult<Vec<RuleRec>> {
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
        out.push(RuleRec {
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
            "isReflexive" => f.is_reflexive = Some(p.bool()?),
            "isImpredicative" => f.flags[0] = Some(p.bool()?),
            "isK" => f.flags[1] = Some(p.bool()?),
            "hasProjections" => f.flags[2] = Some(p.bool()?),
            "hasEta" => f.flags[3] = Some(p.bool()?),
            "hasLargeElim" => f.flags[4] = Some(p.bool()?),
            _ => return p.err(format!("unknown declaration field {k:?}")),
        }
    }
    Ok(f)
}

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
                        // spec 014 FR27: an inductive type of an older lean4export format,
                        // which records none of the five flags.
                        if f.flags.iter().all(Option::is_none) {
                            return p.err(FLAGS_MISSING);
                        }
                        v.push(IndRec {
                            cval: f.cval(p)?,
                            num_params: need(p, f.num_params, "numParams")?,
                            num_indices: need(p, f.num_indices, "numIndices")?,
                            all: need(p, f.all.take(), "all")?,
                            ctors: need(p, f.ctors.take(), "ctors")?,
                            num_nested: need(p, f.num_nested, "numNested")?,
                            is_rec: need(p, f.is_rec, "isRec")?,
                            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
                            is_impredicative: need(p, f.flags[0], "isImpredicative")?,
                            is_k: need(p, f.flags[1], "isK")?,
                            has_projections: need(p, f.flags[2], "hasProjections")?,
                            has_eta: need(p, f.flags[3], "hasEta")?,
                            has_large_elim: need(p, f.flags[4], "hasLargeElim")?,
                        });
                    }
                    types = Some(v);
                }
                "ctors" => {
                    let mut v = Vec::new();
                    let mut a = p.arr()?;
                    while a.next(p)? {
                        let mut f = decl_fields(p)?;
                        v.push(CtorRec {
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
                        v.push(RecRec {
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
    Ok(match kind {
        "axiom" => DRec::Axiom {
            cval,
            is_unsafe: need(p, f.is_unsafe, "isUnsafe")?,
        },
        "def" => DRec::Def {
            cval,
            value: need(p, f.value, "value")?,
            hints: need(p, f.hints, "hints")?,
            safety: need(p, f.safety, "safety")?,
            all: need(p, f.all.take(), "all")?,
        },
        "thm" => DRec::Thm {
            cval,
            value: need(p, f.value, "value")?,
            all: need(p, f.all.take(), "all")?,
        },
        "opaque" => DRec::Opaque {
            cval,
            value: need(p, f.value, "value")?,
            // Safe when left out, as Lean's reader takes it (`LeanExport/Parse.lean`'s
            // `parseOpaqueInfo`: "until the exporter always includes isUnsafe").
            is_unsafe: f.is_unsafe.unwrap_or(false),
            all: need(p, f.all.take(), "all")?,
        },
        "quot" => DRec::Quot {
            cval,
            kind: need(p, f.kind, "kind")?,
        },
        _ => return p.err(format!("unknown declaration kind {kind:?}")),
    })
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
    let mut p = P::new(line);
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
                            comp = Some(Comp::Str(ar.push_str(&s)));
                        }
                        "i" if num => comp = Some(Comp::Num(p.u64()?)),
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
                        "nondep" | "nonDep" => nd = Some(p.bool()?),
                        _ => return p.err(format!("unknown letE field {k2:?}")),
                    }
                }
                Body::Expr(ERec::Let(
                    need(&p, name, "name")?,
                    need(&p, ty, "type")?,
                    need(&p, val, "value")?,
                    need(&p, b, "body")?,
                    nd.unwrap_or(false),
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
                let digits: std::borrow::Cow<'_, str> = if p.peek() == b'"' {
                    p.string()?
                } else {
                    std::borrow::Cow::Borrowed(p.digits()?)
                };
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
                let s = p.string()?;
                if s.len() % 2 != 0
                    || !s
                        .bytes()
                        .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
                {
                    return p.err("byteArrayVal is not a lowercase hexadecimal string");
                }
                Body::Expr(ERec::ByteArray(ar.push_str(&s)))
            }
            "mdata" => {
                let mut e = None;
                let mut o2 = p.obj()?;
                while let Some(k2) = o2.next_key(&mut p)? {
                    match &*k2 {
                        "expr" => e = Some(p.u64()?),
                        _ => p.skip()?,
                    }
                }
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

/// Decode a validated even-length lowercase hexadecimal string into bytes.
pub fn decode_hex(s: &str) -> Option<Vec<u8>> {
    if s.len() % 2 != 0 {
        return None;
    }
    let hex = |b: u8| match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    };
    let mut out = Vec::with_capacity(s.len() / 2);
    for pair in s.as_bytes().chunks_exact(2) {
        out.push((hex(pair[0])? << 4) | hex(pair[1])?);
    }
    Some(out)
}
