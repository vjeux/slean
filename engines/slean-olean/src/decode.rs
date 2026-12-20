//! Typed decoding of Lean values (names, levels, expressions, declarations) from an [`Image`]
//! into any term representation implementing [`TermSink`].
//!
//! Object layouts follow lean4 v4.36.0 (`src/Init/Prelude.lean`, `src/Lean/Level.lean`,
//! `src/Lean/Expr.lean`, `src/Lean/Declaration.lean`, `src/Lean/Data/KVMap.lean`): a
//! constructor object holds its non-scalar fields in order, then its scalar fields (largest
//! first; computed fields such as `Expr.data` count as scalar fields), and nullary
//! constructors without computed fields are boxed scalars. Single-field structures
//! (`FVarId`, `MVarId`, `LMVarId`, `KVMap`, `String.Pos.Raw`) are represented by their field.
//!
//! Objects in one chain are maximally shared (the compactor deduplicates identical objects), so
//! the decoder memoizes by address: each object is decoded once per [`Decoder`].

use crate::error::{Result, corrupt};
use crate::image::{Image, Int, Nat, Ptr, TAG_STRING, check_child};
use rustc_hash::FxHashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    Default = 0,
    Implicit = 1,
    StrictImplicit = 2,
    InstImplicit = 3,
}

impl BinderInfo {
    pub fn from_u8(b: u8) -> Option<BinderInfo> {
        Some(match b {
            0 => BinderInfo::Default,
            1 => BinderInfo::Implicit,
            2 => BinderInfo::StrictImplicit,
            3 => BinderInfo::InstImplicit,
            _ => return None,
        })
    }
}

/// `Lean.DataValue`, with names as the sink's ids.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DataValue<N> {
    Str(String),
    Bool(bool),
    Name(N),
    Nat(Nat),
    Int(Int),
    Syntax(Box<Syntax<N>>),
}

/// `Lean.Syntax`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Syntax<N> {
    Missing,
    Node {
        info: SourceInfo,
        kind: N,
        args: Vec<Syntax<N>>,
    },
    Atom {
        info: SourceInfo,
        val: String,
    },
    Ident {
        info: SourceInfo,
        raw_val: Substring,
        val: N,
        preresolved: Vec<Preresolved<N>>,
    },
}

/// `Lean.SourceInfo`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SourceInfo {
    Original {
        leading: Substring,
        pos: u64,
        trailing: Substring,
        end_pos: u64,
    },
    Synthetic {
        pos: u64,
        end_pos: u64,
        canonical: bool,
    },
    None,
}

/// `Substring.Raw`: a string and two byte positions.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Substring {
    pub str: String,
    pub start: u64,
    pub stop: u64,
}

/// `Lean.Syntax.Preresolved`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Preresolved<N> {
    Namespace(N),
    Decl(N, Vec<String>),
}

/// A term representation the decoder builds into. Constructors take child ids; the decoder
/// calls each one once per distinct object.
pub trait TermSink {
    type Name: Copy;
    type Level: Copy;
    type Levels: Copy;
    type Expr: Copy;
    type MData: Copy;

    fn name_anon(&mut self) -> Self::Name;
    fn name_str(&mut self, pre: Self::Name, s: &str) -> Self::Name;
    fn name_num(&mut self, pre: Self::Name, n: u64) -> Self::Name;

    fn level_zero(&mut self) -> Self::Level;
    fn level_succ(&mut self, l: Self::Level) -> Self::Level;
    fn level_max(&mut self, a: Self::Level, b: Self::Level) -> Self::Level;
    fn level_imax(&mut self, a: Self::Level, b: Self::Level) -> Self::Level;
    fn level_param(&mut self, n: Self::Name) -> Self::Level;
    fn level_mvar(&mut self, n: Self::Name) -> Self::Level;
    fn levels(&mut self, ls: &[Self::Level]) -> Self::Levels;

    fn expr_bvar(&mut self, idx: u32) -> Self::Expr;
    fn expr_fvar(&mut self, id: Self::Name) -> Self::Expr;
    fn expr_mvar(&mut self, id: Self::Name) -> Self::Expr;
    fn expr_sort(&mut self, l: Self::Level) -> Self::Expr;
    fn expr_const(&mut self, n: Self::Name, ls: Self::Levels) -> Self::Expr;
    fn expr_app(&mut self, f: Self::Expr, a: Self::Expr) -> Self::Expr;
    fn expr_lam(
        &mut self,
        n: Self::Name,
        bi: BinderInfo,
        ty: Self::Expr,
        body: Self::Expr,
    ) -> Self::Expr;
    fn expr_forall(
        &mut self,
        n: Self::Name,
        bi: BinderInfo,
        ty: Self::Expr,
        body: Self::Expr,
    ) -> Self::Expr;
    fn expr_let(
        &mut self,
        n: Self::Name,
        ty: Self::Expr,
        val: Self::Expr,
        body: Self::Expr,
        non_dep: bool,
    ) -> Self::Expr;
    fn expr_lit_nat(&mut self, n: &Nat) -> Self::Expr;
    fn expr_lit_str(&mut self, s: &str) -> Self::Expr;
    fn expr_lit_byte_array(&mut self, b: &[u8]) -> Self::Expr;
    fn expr_mdata(&mut self, m: Self::MData, e: Self::Expr) -> Self::Expr;
    fn expr_proj(&mut self, struct_name: Self::Name, idx: u32, e: Self::Expr) -> Self::Expr;

    fn mdata(&mut self, kvs: Vec<(Self::Name, DataValue<Self::Name>)>) -> Self::MData;
}

// Constructor tags.
pub mod tag {
    pub const LEVEL_ZERO: u8 = 0;
    pub const LEVEL_SUCC: u8 = 1;
    pub const LEVEL_MAX: u8 = 2;
    pub const LEVEL_IMAX: u8 = 3;
    pub const LEVEL_PARAM: u8 = 4;
    pub const LEVEL_MVAR: u8 = 5;

    pub const EXPR_BVAR: u8 = 0;
    pub const EXPR_FVAR: u8 = 1;
    pub const EXPR_MVAR: u8 = 2;
    pub const EXPR_SORT: u8 = 3;
    pub const EXPR_CONST: u8 = 4;
    pub const EXPR_APP: u8 = 5;
    pub const EXPR_LAM: u8 = 6;
    pub const EXPR_FORALL: u8 = 7;
    pub const EXPR_LET: u8 = 8;
    pub const EXPR_LIT: u8 = 9;
    pub const EXPR_MDATA: u8 = 10;
    pub const EXPR_PROJ: u8 = 11;

    pub const AXIOM: u8 = 0;
    pub const DEFN: u8 = 1;
    pub const THM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const REC: u8 = 7;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DefinitionSafety {
    Unsafe = 0,
    Safe = 1,
    Partial = 2,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum QuotKind {
    Type = 0,
    Ctor = 1,
    Lift = 2,
    Ind = 3,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ConstantVal<N, E> {
    pub name: N,
    pub level_params: Vec<N>,
    pub ty: E,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct RecursorRule<N, E> {
    pub ctor: N,
    pub nfields: u64,
    pub rhs: E,
}

/// `Lean.ConstantInfo`. `Nat` fields that never exceed 64 bits in practice are `u64`; a
/// larger value is a decoding error, not a silent truncation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ConstantInfo<N, E> {
    Axiom {
        cv: ConstantVal<N, E>,
        is_unsafe: bool,
    },
    Defn {
        cv: ConstantVal<N, E>,
        value: E,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
        all: Vec<N>,
    },
    Thm {
        cv: ConstantVal<N, E>,
        value: E,
        all: Vec<N>,
    },
    Opaque {
        cv: ConstantVal<N, E>,
        value: E,
        is_unsafe: bool,
        all: Vec<N>,
    },
    Quot {
        cv: ConstantVal<N, E>,
        kind: QuotKind,
    },
    Induct {
        cv: ConstantVal<N, E>,
        num_params: u64,
        num_indices: u64,
        all: Vec<N>,
        ctors: Vec<N>,
        num_nested: u64,
        is_rec: bool,
        is_unsafe: bool,
        is_impredicative: bool,
        is_k: bool,
        has_projections: bool,
        has_eta: bool,
        has_large_elim: bool,
    },
    Ctor {
        cv: ConstantVal<N, E>,
        induct: N,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
        is_unsafe: bool,
    },
    Rec {
        cv: ConstantVal<N, E>,
        all: Vec<N>,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        rules: Vec<RecursorRule<N, E>>,
        k: bool,
        is_unsafe: bool,
    },
}

impl<N, E> ConstantInfo<N, E> {
    pub fn cv(&self) -> &ConstantVal<N, E> {
        match self {
            ConstantInfo::Axiom { cv, .. }
            | ConstantInfo::Defn { cv, .. }
            | ConstantInfo::Thm { cv, .. }
            | ConstantInfo::Opaque { cv, .. }
            | ConstantInfo::Quot { cv, .. }
            | ConstantInfo::Induct { cv, .. }
            | ConstantInfo::Ctor { cv, .. }
            | ConstantInfo::Rec { cv, .. } => cv,
        }
    }

    pub fn name(&self) -> &N {
        &self.cv().name
    }

    pub fn kind_str(&self) -> &'static str {
        match self {
            ConstantInfo::Axiom { .. } => "axiom",
            ConstantInfo::Defn { .. } => "def",
            ConstantInfo::Thm { .. } => "theorem",
            ConstantInfo::Opaque { .. } => "opaque",
            ConstantInfo::Quot { .. } => "quot",
            ConstantInfo::Induct { .. } => "inductive",
            ConstantInfo::Ctor { .. } => "constructor",
            ConstantInfo::Rec { .. } => "recursor",
        }
    }

    /// The value of a definition, theorem or opaque.
    pub fn value(&self) -> Option<&E> {
        match self {
            ConstantInfo::Defn { value, .. }
            | ConstantInfo::Thm { value, .. }
            | ConstantInfo::Opaque { value, .. } => Some(value),
            _ => None,
        }
    }

    /// Lean's `ConstantInfo.isUnsafe`.
    pub fn is_unsafe(&self) -> bool {
        match self {
            ConstantInfo::Axiom { is_unsafe, .. }
            | ConstantInfo::Opaque { is_unsafe, .. }
            | ConstantInfo::Induct { is_unsafe, .. }
            | ConstantInfo::Ctor { is_unsafe, .. }
            | ConstantInfo::Rec { is_unsafe, .. } => *is_unsafe,
            ConstantInfo::Defn { safety, .. } => *safety == DefinitionSafety::Unsafe,
            ConstantInfo::Thm { .. } | ConstantInfo::Quot { .. } => false,
        }
    }
}

/// A decoded `ConstantInfo` and, when its theorem value was left undecoded, that value's pointer
/// ([`Decoder::constant_opts`]).
pub type ConstantWithProof<N, E> = (ConstantInfo<N, E>, Option<Ptr>);

/// Decodes objects of one [`Image`] into a [`TermSink`], memoizing by address.
pub struct Decoder<'a, S: TermSink> {
    pub img: &'a Image,
    pub sink: &'a mut S,
    names: FxHashMap<u64, S::Name>,
    levels: FxHashMap<u64, S::Level>,
    level_lists: FxHashMap<u64, S::Levels>,
    exprs: FxHashMap<u64, S::Expr>,
    mdatas: FxHashMap<u64, S::MData>,
    anon: S::Name,
    stack: Vec<(Ptr, bool)>,
}

/// Maximum nesting of `Syntax` inside `mdata` values (decoded recursively).
const MAX_SYNTAX_DEPTH: usize = 4096;

impl<'a, S: TermSink> Decoder<'a, S> {
    pub fn new(img: &'a Image, sink: &'a mut S) -> Self {
        let anon = sink.name_anon();
        Decoder {
            img,
            sink,
            names: FxHashMap::default(),
            levels: FxHashMap::default(),
            level_lists: FxHashMap::default(),
            exprs: FxHashMap::default(),
            mdatas: FxHashMap::default(),
            anon,
            stack: Vec::new(),
        }
    }

    pub fn name(&mut self, p: Ptr) -> Result<S::Name> {
        if let Some(n) = p.unbox() {
            if n != 0 {
                return Err(corrupt(format!("expected a Name, found box({n})")));
            }
            return Ok(self.anon);
        }
        if let Some(&n) = self.names.get(&p.0) {
            return Ok(n);
        }
        // Walk up to the first memoized (or anonymous) prefix, then build back down.
        let mut chain = Vec::new();
        let mut q = p;
        let mut base = self.anon;
        loop {
            if q.is_scalar() {
                if q.unbox() != Some(0) {
                    return Err(corrupt(format!("expected a Name, found {q:?}")));
                }
                break;
            }
            if let Some(&n) = self.names.get(&q.0) {
                base = n;
                break;
            }
            let o = self.img.ctor(q, "a Name")?;
            if o.num_objs() != 2 || !(o.tag() == 1 || o.tag() == 2) {
                return Err(corrupt(format!("expected a Name at {q:?}")));
            }
            let pre = o.field(0)?;
            check_child(q, pre)?;
            chain.push((q, o.tag(), o.field(1)?));
            q = pre;
        }
        let mut cur = base;
        for &(q, tag, comp) in chain.iter().rev() {
            cur = if tag == 1 {
                let s = self.img.str(comp)?;
                self.sink.name_str(cur, s)
            } else {
                let n = self.img.small_nat(comp)?;
                self.sink.name_num(cur, n)
            };
            self.names.insert(q.0, cur);
        }
        Ok(cur)
    }

    pub fn names_list(&mut self, p: Ptr) -> Result<Vec<S::Name>> {
        let ps = self.img.list(p)?;
        ps.into_iter().map(|q| self.name(q)).collect()
    }

    pub fn level(&mut self, p: Ptr) -> Result<S::Level> {
        if let Some(&l) = self.levels.get(&p.0) {
            return Ok(l);
        }
        let base = self.stack.len();
        let r = self.level_loop(p, base);
        self.stack.truncate(base);
        r?;
        Ok(self.levels[&p.0])
    }

    fn level_loop(&mut self, p: Ptr, base: usize) -> Result<()> {
        self.stack.push((p, false));
        while self.stack.len() > base {
            let (q, expanded) = *self.stack.last().unwrap();
            if self.levels.contains_key(&q.0) {
                self.stack.pop();
                continue;
            }
            if q.is_scalar() {
                // `Level.zero` would be boxed if it had no computed field; accept both.
                if q.unbox() != Some(0) {
                    return Err(corrupt(format!("expected a Level, found {q:?}")));
                }
                let z = self.sink.level_zero();
                self.levels.insert(q.0, z);
                self.stack.pop();
                continue;
            }
            let o = self.img.ctor(q, "a Level")?;
            let t = o.tag();
            let nkids = match t {
                tag::LEVEL_SUCC => 1,
                tag::LEVEL_MAX | tag::LEVEL_IMAX => 2,
                tag::LEVEL_ZERO => 0,
                tag::LEVEL_PARAM | tag::LEVEL_MVAR => 0,
                _ => return Err(corrupt(format!("expected a Level at {q:?}, found tag {t}"))),
            };
            let nobjs = if t == tag::LEVEL_ZERO {
                0
            } else {
                nkids.max(1)
            };
            if o.num_objs() != nobjs {
                return Err(corrupt(format!(
                    "Level at {q:?} (tag {t}) has {} fields",
                    o.num_objs()
                )));
            }
            if !expanded {
                self.stack.last_mut().unwrap().1 = true;
                for i in (0..nkids).rev() {
                    let c = o.field(i)?;
                    check_child(q, c)?;
                    if !self.levels.contains_key(&c.0) {
                        self.stack.push((c, false));
                    }
                }
                continue;
            }
            self.stack.pop();
            let kid = |s: &Self, i: usize| -> Result<S::Level> {
                let c = o.field(i)?;
                s.levels
                    .get(&c.0)
                    .copied()
                    .ok_or_else(|| corrupt(format!("Level child {c:?} of {q:?} not decoded")))
            };
            let l = match t {
                tag::LEVEL_ZERO => self.sink.level_zero(),
                tag::LEVEL_SUCC => {
                    let a = kid(self, 0)?;
                    self.sink.level_succ(a)
                }
                tag::LEVEL_MAX => {
                    let (a, b) = (kid(self, 0)?, kid(self, 1)?);
                    self.sink.level_max(a, b)
                }
                tag::LEVEL_IMAX => {
                    let (a, b) = (kid(self, 0)?, kid(self, 1)?);
                    self.sink.level_imax(a, b)
                }
                tag::LEVEL_PARAM => {
                    let n = self.name(o.field(0)?)?;
                    self.sink.level_param(n)
                }
                _ => {
                    let n = self.name(o.field(0)?)?;
                    self.sink.level_mvar(n)
                }
            };
            self.levels.insert(q.0, l);
        }
        Ok(())
    }

    pub fn level_list(&mut self, p: Ptr) -> Result<S::Levels> {
        if let Some(&ls) = self.level_lists.get(&p.0) {
            return Ok(ls);
        }
        let ps = self.img.list(p)?;
        let mut v = Vec::with_capacity(ps.len());
        for q in ps {
            v.push(self.level(q)?);
        }
        let ls = self.sink.levels(&v);
        self.level_lists.insert(p.0, ls);
        Ok(ls)
    }

    pub fn expr(&mut self, p: Ptr) -> Result<S::Expr> {
        if let Some(&e) = self.exprs.get(&p.0) {
            return Ok(e);
        }
        let base = self.stack.len();
        let r = self.expr_loop(p, base);
        self.stack.truncate(base);
        r?;
        Ok(self.exprs[&p.0])
    }

    /// The constants the expression at `p` refers to, as `collect_consts` finds them in a decoded
    /// term (a projection's structure included), without decoding the expression: only the
    /// names of its constants (`visited`: a scratch set of objects).
    pub fn const_refs(
        &mut self,
        p: Ptr,
        visited: &mut rustc_hash::FxHashSet<u64>,
        out: &mut Vec<S::Name>,
    ) -> Result<()> {
        let mut todo = vec![p];
        while let Some(q) = todo.pop() {
            if !visited.insert(q.0) {
                continue;
            }
            let o = self.img.ctor(q, "an Expr")?;
            match o.tag() {
                tag::EXPR_CONST => out.push(self.name(o.field(0)?)?),
                tag::EXPR_PROJ => {
                    out.push(self.name(o.field(0)?)?);
                    let c = o.field(2)?;
                    check_child(q, c)?;
                    todo.push(c);
                }
                t => {
                    let kids: &[usize] = match t {
                        tag::EXPR_APP => &[0, 1],
                        tag::EXPR_LAM | tag::EXPR_FORALL => &[1, 2],
                        tag::EXPR_LET => &[1, 2, 3],
                        tag::EXPR_MDATA => &[1],
                        _ => &[],
                    };
                    for &i in kids {
                        let c = o.field(i)?;
                        check_child(q, c)?;
                        todo.push(c);
                    }
                }
            }
        }
        Ok(())
    }

    fn expr_loop(&mut self, p: Ptr, base: usize) -> Result<()> {
        self.stack.push((p, false));
        while self.stack.len() > base {
            let (q, expanded) = *self.stack.last().unwrap();
            if self.exprs.contains_key(&q.0) {
                self.stack.pop();
                continue;
            }
            let o = self.img.ctor(q, "an Expr")?;
            let t = o.tag();
            if !expanded {
                self.stack.last_mut().unwrap().1 = true;
                let kids: &[usize] = match t {
                    tag::EXPR_APP => &[0, 1],
                    tag::EXPR_LAM | tag::EXPR_FORALL => &[1, 2],
                    tag::EXPR_LET => &[1, 2, 3],
                    tag::EXPR_MDATA => &[1],
                    tag::EXPR_PROJ => &[2],
                    _ => &[],
                };
                for &i in kids.iter().rev() {
                    let c = o.field(i)?;
                    check_child(q, c)?;
                    if !self.exprs.contains_key(&c.0) {
                        self.stack.push((c, false));
                    }
                }
                continue;
            }
            self.stack.pop();
            let e = self.build_expr(q, &o)?;
            self.exprs.insert(q.0, e);
        }
        Ok(())
    }

    fn build_expr(&mut self, q: Ptr, o: &crate::image::Obj<'_>) -> Result<S::Expr> {
        let t = o.tag();
        let want = match t {
            tag::EXPR_BVAR | tag::EXPR_FVAR | tag::EXPR_MVAR | tag::EXPR_SORT | tag::EXPR_LIT => 1,
            tag::EXPR_CONST | tag::EXPR_APP | tag::EXPR_MDATA => 2,
            tag::EXPR_LAM | tag::EXPR_FORALL | tag::EXPR_PROJ => 3,
            tag::EXPR_LET => 4,
            _ => return Err(corrupt(format!("expected an Expr at {q:?}, found tag {t}"))),
        };
        if o.num_objs() != want {
            return Err(corrupt(format!(
                "Expr at {q:?} (tag {t}) has {} fields, expected {want}",
                o.num_objs()
            )));
        }
        let child = |s: &Self, i: usize| -> Result<S::Expr> {
            let c = o.field(i)?;
            s.exprs
                .get(&c.0)
                .copied()
                .ok_or_else(|| corrupt(format!("Expr child {c:?} of {q:?} not decoded")))
        };
        Ok(match t {
            tag::EXPR_BVAR => {
                let n = self.img.small_nat(o.field(0)?)?;
                let i = u32::try_from(n)
                    .map_err(|_| corrupt(format!("bvar index {n} at {q:?} exceeds 32 bits")))?;
                self.sink.expr_bvar(i)
            }
            tag::EXPR_FVAR => {
                let n = self.name(o.field(0)?)?;
                self.sink.expr_fvar(n)
            }
            tag::EXPR_MVAR => {
                let n = self.name(o.field(0)?)?;
                self.sink.expr_mvar(n)
            }
            tag::EXPR_SORT => {
                let l = self.level(o.field(0)?)?;
                self.sink.expr_sort(l)
            }
            tag::EXPR_CONST => {
                let n = self.name(o.field(0)?)?;
                let ls = self.level_list(o.field(1)?)?;
                self.sink.expr_const(n, ls)
            }
            tag::EXPR_APP => {
                let f = child(self, 0)?;
                let a = child(self, 1)?;
                self.sink.expr_app(f, a)
            }
            tag::EXPR_LAM | tag::EXPR_FORALL => {
                let n = self.name(o.field(0)?)?;
                let ty = child(self, 1)?;
                let body = child(self, 2)?;
                let b = o.scalar_u8(8)?;
                let bi = BinderInfo::from_u8(b)
                    .ok_or_else(|| corrupt(format!("binder info {b} at {q:?}")))?;
                if t == tag::EXPR_LAM {
                    self.sink.expr_lam(n, bi, ty, body)
                } else {
                    self.sink.expr_forall(n, bi, ty, body)
                }
            }
            tag::EXPR_LET => {
                let n = self.name(o.field(0)?)?;
                let ty = child(self, 1)?;
                let val = child(self, 2)?;
                let body = child(self, 3)?;
                let nd = o.scalar_bool(8)?;
                self.sink.expr_let(n, ty, val, body, nd)
            }
            tag::EXPR_LIT => {
                let l = o.field(0)?;
                let lo = self.img.ctor(l, "a Literal")?;
                if lo.num_objs() != 1 {
                    return Err(corrupt(format!("expected a Literal at {l:?}")));
                }
                match lo.tag() {
                    0 => {
                        let n = self.img.nat(lo.field(0)?)?;
                        self.sink.expr_lit_nat(&n)
                    }
                    1 => {
                        let s = self.img.str(lo.field(0)?)?;
                        self.sink.expr_lit_str(s)
                    }
                    2 => {
                        let b = self.img.byte_array(lo.field(0)?)?;
                        self.sink.expr_lit_byte_array(b)
                    }
                    lt => return Err(corrupt(format!("Literal tag {lt} at {l:?}"))),
                }
            }
            tag::EXPR_MDATA => {
                let m = self.mdata(o.field(0)?)?;
                let e = child(self, 1)?;
                self.sink.expr_mdata(m, e)
            }
            tag::EXPR_PROJ => {
                let n = self.name(o.field(0)?)?;
                let i = self.img.small_nat(o.field(1)?)?;
                let i = u32::try_from(i)
                    .map_err(|_| corrupt(format!("proj index {i} at {q:?} exceeds 32 bits")))?;
                let e = child(self, 2)?;
                self.sink.expr_proj(n, i, e)
            }
            _ => unreachable!(),
        })
    }

    /// A `KVMap` (`List (Name × DataValue)`).
    pub fn mdata(&mut self, p: Ptr) -> Result<S::MData> {
        if let Some(&m) = self.mdatas.get(&p.0) {
            return Ok(m);
        }
        let mut kvs = Vec::new();
        for kv in self.img.list(p)? {
            let pair = self.img.ctor(kv, "a KVMap entry")?;
            if pair.tag() != 0 || pair.num_objs() != 2 {
                return Err(corrupt(format!("expected a pair at {kv:?}")));
            }
            let k = self.name(pair.field(0)?)?;
            let v = self.data_value(pair.field(1)?)?;
            kvs.push((k, v));
        }
        let m = self.sink.mdata(kvs);
        self.mdatas.insert(p.0, m);
        Ok(m)
    }

    pub fn data_value(&mut self, p: Ptr) -> Result<DataValue<S::Name>> {
        let o = self.img.ctor(p, "a DataValue")?;
        Ok(match (o.tag(), o.num_objs()) {
            (0, 1) => DataValue::Str(self.img.str(o.field(0)?)?.to_owned()),
            (1, 0) => DataValue::Bool(o.scalar_bool(0)?),
            (2, 1) => DataValue::Name(self.name(o.field(0)?)?),
            (3, 1) => DataValue::Nat(self.img.nat(o.field(0)?)?),
            (4, 1) => DataValue::Int(self.img.int(o.field(0)?)?),
            (5, 1) => DataValue::Syntax(Box::new(self.syntax(o.field(0)?, 0)?)),
            (t, n) => {
                return Err(corrupt(format!(
                    "expected a DataValue at {p:?}, found tag {t} with {n} fields"
                )));
            }
        })
    }

    pub fn syntax(&mut self, p: Ptr, depth: usize) -> Result<Syntax<S::Name>> {
        if depth > MAX_SYNTAX_DEPTH {
            return Err(corrupt(format!("Syntax at {p:?} is nested too deeply")));
        }
        if let Some(n) = p.unbox() {
            return match n {
                0 => Ok(Syntax::Missing),
                _ => Err(corrupt(format!("expected a Syntax, found box({n})"))),
            };
        }
        let o = self.img.ctor(p, "a Syntax")?;
        Ok(match (o.tag(), o.num_objs()) {
            (1, 3) => {
                let info = self.source_info(o.field(0)?)?;
                let kind = self.name(o.field(1)?)?;
                let mut args = Vec::new();
                for a in self.img.array(o.field(2)?)? {
                    check_child(p, a)?;
                    args.push(self.syntax(a, depth + 1)?);
                }
                Syntax::Node { info, kind, args }
            }
            (2, 2) => Syntax::Atom {
                info: self.source_info(o.field(0)?)?,
                val: self.img.str(o.field(1)?)?.to_owned(),
            },
            (3, 4) => {
                let info = self.source_info(o.field(0)?)?;
                let raw_val = self.substring(o.field(1)?)?;
                let val = self.name(o.field(2)?)?;
                let mut preresolved = Vec::new();
                for pr in self.img.list(o.field(3)?)? {
                    let po = self.img.ctor(pr, "a Syntax.Preresolved")?;
                    preresolved.push(match (po.tag(), po.num_objs()) {
                        (0, 1) => Preresolved::Namespace(self.name(po.field(0)?)?),
                        (1, 2) => {
                            let n = self.name(po.field(0)?)?;
                            let mut fields = Vec::new();
                            for f in self.img.list(po.field(1)?)? {
                                fields.push(self.img.str(f)?.to_owned());
                            }
                            Preresolved::Decl(n, fields)
                        }
                        (t, _) => {
                            return Err(corrupt(format!("Syntax.Preresolved tag {t} at {pr:?}")));
                        }
                    });
                }
                Syntax::Ident {
                    info,
                    raw_val,
                    val,
                    preresolved,
                }
            }
            (t, n) => {
                return Err(corrupt(format!(
                    "expected a Syntax at {p:?}, found tag {t} with {n} fields"
                )));
            }
        })
    }

    pub fn source_info(&mut self, p: Ptr) -> Result<SourceInfo> {
        if let Some(n) = p.unbox() {
            return match n {
                2 => Ok(SourceInfo::None),
                _ => Err(corrupt(format!("expected a SourceInfo, found box({n})"))),
            };
        }
        let o = self.img.ctor(p, "a SourceInfo")?;
        Ok(match (o.tag(), o.num_objs()) {
            (0, 4) => SourceInfo::Original {
                leading: self.substring(o.field(0)?)?,
                pos: self.img.small_nat(o.field(1)?)?,
                trailing: self.substring(o.field(2)?)?,
                end_pos: self.img.small_nat(o.field(3)?)?,
            },
            (1, 2) => SourceInfo::Synthetic {
                pos: self.img.small_nat(o.field(0)?)?,
                end_pos: self.img.small_nat(o.field(1)?)?,
                canonical: o.scalar_bool(0)?,
            },
            (t, n) => {
                return Err(corrupt(format!(
                    "expected a SourceInfo at {p:?}, found tag {t} with {n} fields"
                )));
            }
        })
    }

    pub fn substring(&mut self, p: Ptr) -> Result<Substring> {
        let o = self.img.ctor(p, "a Substring")?;
        if o.tag() != 0 || o.num_objs() != 3 {
            return Err(corrupt(format!("expected a Substring at {p:?}")));
        }
        Ok(Substring {
            str: self.img.str(o.field(0)?)?.to_owned(),
            start: self.img.small_nat(o.field(1)?)?,
            stop: self.img.small_nat(o.field(2)?)?,
        })
    }

    fn constant_val(&mut self, p: Ptr) -> Result<ConstantVal<S::Name, S::Expr>> {
        let o = self.img.ctor(p, "a ConstantVal")?;
        if o.tag() != 0 || o.num_objs() != 3 {
            return Err(corrupt(format!("expected a ConstantVal at {p:?}")));
        }
        Ok(ConstantVal {
            name: self.name(o.field(0)?)?,
            level_params: self.names_list(o.field(1)?)?,
            ty: self.expr(o.field(2)?)?,
        })
    }

    fn small_nat_field(&self, o: &crate::image::Obj<'_>, i: usize) -> Result<u64> {
        self.img.small_nat(o.field(i)?)
    }

    /// A `ConstantInfo`.
    pub fn constant(&mut self, p: Ptr) -> Result<ConstantInfo<S::Name, S::Expr>> {
        Ok(self.constant_opts(p, true)?.0)
    }

    /// A `ConstantInfo`, optionally without decoding a theorem's value: then the returned
    /// `value` is the theorem's type as a placeholder, and the value's pointer is returned beside
    /// it (for decoding proofs separately, on demand).
    pub fn constant_opts(
        &mut self,
        p: Ptr,
        thm_value: bool,
    ) -> Result<ConstantWithProof<S::Name, S::Expr>> {
        let mut proof = None;
        let ci = self.img.ctor(p, "a ConstantInfo")?;
        if ci.num_objs() != 1 {
            return Err(corrupt(format!("expected a ConstantInfo at {p:?}")));
        }
        let vp = ci.field(0)?;
        let v = self.img.ctor(vp, "a ConstantInfo value")?;
        let expect = |n: usize| -> Result<()> {
            if v.tag() != 0 || v.num_objs() != n {
                return Err(corrupt(format!(
                    "ConstantInfo value at {vp:?} (kind {}) has {} fields, expected {n}",
                    ci.tag(),
                    v.num_objs()
                )));
            }
            Ok(())
        };
        let c = match ci.tag() {
            tag::AXIOM => {
                expect(1)?;
                ConstantInfo::Axiom {
                    cv: self.constant_val(v.field(0)?)?,
                    is_unsafe: v.scalar_bool(0)?,
                }
            }
            tag::DEFN => {
                expect(4)?;
                let hp = v.field(2)?;
                let hints = match hp.unbox() {
                    Some(0) => ReducibilityHints::Opaque,
                    Some(1) => ReducibilityHints::Abbrev,
                    Some(n) => return Err(corrupt(format!("ReducibilityHints box({n})"))),
                    None => {
                        let h = self.img.ctor(hp, "ReducibilityHints")?;
                        if h.tag() != 2 || h.num_objs() != 0 {
                            return Err(corrupt(format!("expected ReducibilityHints at {hp:?}")));
                        }
                        ReducibilityHints::Regular(h.scalar_u32(0)?)
                    }
                };
                let safety = match v.scalar_u8(0)? {
                    0 => DefinitionSafety::Unsafe,
                    1 => DefinitionSafety::Safe,
                    2 => DefinitionSafety::Partial,
                    s => return Err(corrupt(format!("DefinitionSafety {s} at {vp:?}"))),
                };
                ConstantInfo::Defn {
                    cv: self.constant_val(v.field(0)?)?,
                    value: self.expr(v.field(1)?)?,
                    hints,
                    safety,
                    all: self.names_list(v.field(3)?)?,
                }
            }
            tag::THM => {
                expect(3)?;
                let cv = self.constant_val(v.field(0)?)?;
                let value = if thm_value {
                    self.expr(v.field(1)?)?
                } else {
                    proof = Some(v.field(1)?);
                    cv.ty
                };
                ConstantInfo::Thm {
                    cv,
                    value,
                    all: self.names_list(v.field(2)?)?,
                }
            }
            tag::OPAQUE => {
                expect(3)?;
                ConstantInfo::Opaque {
                    cv: self.constant_val(v.field(0)?)?,
                    value: self.expr(v.field(1)?)?,
                    is_unsafe: v.scalar_bool(0)?,
                    all: self.names_list(v.field(2)?)?,
                }
            }
            tag::QUOT => {
                expect(1)?;
                let kind = match v.scalar_u8(0)? {
                    0 => QuotKind::Type,
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    k => return Err(corrupt(format!("QuotKind {k} at {vp:?}"))),
                };
                ConstantInfo::Quot {
                    cv: self.constant_val(v.field(0)?)?,
                    kind,
                }
            }
            tag::INDUCT => {
                expect(6)?;
                ConstantInfo::Induct {
                    cv: self.constant_val(v.field(0)?)?,
                    num_params: self.small_nat_field(&v, 1)?,
                    num_indices: self.small_nat_field(&v, 2)?,
                    all: self.names_list(v.field(3)?)?,
                    ctors: self.names_list(v.field(4)?)?,
                    num_nested: self.small_nat_field(&v, 5)?,
                    is_rec: v.scalar_bool(0)?,
                    is_unsafe: v.scalar_bool(1)?,
                    is_impredicative: v.scalar_bool(2)?,
                    is_k: v.scalar_bool(3)?,
                    has_projections: v.scalar_bool(4)?,
                    has_eta: v.scalar_bool(5)?,
                    has_large_elim: v.scalar_bool(6)?,
                }
            }
            tag::CTOR => {
                expect(5)?;
                ConstantInfo::Ctor {
                    cv: self.constant_val(v.field(0)?)?,
                    induct: self.name(v.field(1)?)?,
                    cidx: self.small_nat_field(&v, 2)?,
                    num_params: self.small_nat_field(&v, 3)?,
                    num_fields: self.small_nat_field(&v, 4)?,
                    is_unsafe: v.scalar_bool(0)?,
                }
            }
            tag::REC => {
                expect(7)?;
                let mut rules = Vec::new();
                for r in self.img.list(v.field(6)?)? {
                    let ro = self.img.ctor(r, "a RecursorRule")?;
                    if ro.tag() != 0 || ro.num_objs() != 3 {
                        return Err(corrupt(format!("expected a RecursorRule at {r:?}")));
                    }
                    rules.push(RecursorRule {
                        ctor: self.name(ro.field(0)?)?,
                        nfields: self.small_nat_field(&ro, 1)?,
                        rhs: self.expr(ro.field(2)?)?,
                    });
                }
                ConstantInfo::Rec {
                    cv: self.constant_val(v.field(0)?)?,
                    all: self.names_list(v.field(1)?)?,
                    num_params: self.small_nat_field(&v, 2)?,
                    num_indices: self.small_nat_field(&v, 3)?,
                    num_motives: self.small_nat_field(&v, 4)?,
                    num_minors: self.small_nat_field(&v, 5)?,
                    rules,
                    k: v.scalar_bool(0)?,
                    is_unsafe: v.scalar_bool(1)?,
                }
            }
            t => return Err(corrupt(format!("ConstantInfo tag {t} at {p:?}"))),
        };
        Ok((c, proof))
    }

    /// Whether `p` is a `String` object (for heuristics in generic dumps).
    pub fn is_string(&self, p: Ptr) -> bool {
        !p.is_scalar() && self.img.obj(p).is_ok_and(|o| o.tag() == TAG_STRING)
    }
}
