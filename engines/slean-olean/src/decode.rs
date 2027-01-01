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

use crate::agree::{Nodes, found};
use crate::error::{Result, corrupt};
use crate::image::{Image, Ptr, TAG_STRING, check_child};
use crate::writer::{Child, ImageGraph, Node, ObjGraph};
use slean_base::hash::table::FxHashMap;
use slean_base::number::{Integer, Natural};
use slean_base::term_data::{self, Levels};
use slean_base::term_objects;
use slean_term::BinderInfo;
use slean_term::decl::{
    self, AxiomVal, ConstantVal, ConstructorVal, DefinitionSafety, DefinitionVal, InductiveVal,
    OpaqueVal, Parts, QuotKind, QuotVal, RecursorRule, RecursorVal, ReducibilityHints, TheoremVal,
    Valued,
};
use slean_term::form::View;

/// `Lean.ConstantInfo` as a file has it: its counts are numbers of any size there, of which one past 64 bits is a
/// decoding error, not a silent truncation.
pub type ConstantInfo<N, E> = decl::ConstantInfo<N, E, u64>;

/// `Lean.DataValue`, with names as the sink's ids.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DataValue<N> {
    Str(String),
    Bool(bool),
    Name(N),
    Nat(Natural),
    Int(Integer),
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
    fn name_num(&mut self, pre: Self::Name, n: &Natural) -> Self::Name;
    /// Lean's `Name.hash` of `n`.
    fn name_hash(&self, n: Self::Name) -> u64;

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
    fn expr_lit_nat(&mut self, n: &Natural) -> Self::Expr;
    fn expr_lit_str(&mut self, s: &str) -> Self::Expr;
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

/// A decoded `ConstantInfo` and, when its theorem value was left undecoded, that value's pointer
/// ([`Decoder::constant_opts`]).
pub type ConstantWithProof<N, E> = (ConstantInfo<N, E>, Option<Ptr>);

/// Decodes objects of one [`Image`] into a [`TermSink`], memoizing by address.
///
/// Lean keeps a number beside each name, level and expression ([`term_data`]), and goes by that without a look at the parts. So what's made of one has the number beside it here, too, and one
/// whose own number isn't what its parts' numbers make it is an error (spec 014 FR119).
pub struct Decoder<'a, S: TermSink> {
    pub img: &'a Image,
    pub sink: &'a mut S,
    names: FxHashMap<u64, S::Name>,
    levels: FxHashMap<u64, (S::Level, u64)>,
    level_lists: FxHashMap<u64, (S::Levels, Levels)>,
    exprs: FxHashMap<u64, (S::Expr, u64)>,
    mdatas: FxHashMap<u64, S::MData>,
    anon: S::Name,
    stack: Vec<(Ptr, bool)>,
}

/// Maximum nesting of `Syntax` inside `mdata` values (decoded recursively).
const MAX_SYNTAX_DEPTH: usize = 4096;

/// The constant whose `ConstantInfo` is at `p`, its names, terms and counts where they lie.
pub fn constant_at(img: &Image, p: Ptr) -> Result<decl::ConstantInfo<Ptr, Ptr, Ptr>> {
    /// Each part where it lies.
    struct Places;
    impl Parts<Child<Ptr>, Child<Ptr>, Child<Ptr>> for Places {
        type Name = Ptr;
        type Expr = Ptr;
        type Count = Ptr;
        type Error = crate::error::Error;
        fn name(&mut self, n: Child<Ptr>) -> Result<Ptr> {
            Ok(place(n))
        }
        fn expr(&mut self, e: Child<Ptr>) -> Result<Ptr> {
            Ok(place(e))
        }
        fn count(&mut self, c: Child<Ptr>, _: &'static str) -> Result<Ptr> {
            Ok(place(c))
        }
    }
    let place_of = |p: Ptr| match p.is_scalar() {
        true => Child::Scalar(p.0),
        false => Child::Obj(p),
    };
    constant_in(&ImageGraph { img }, place_of(p))?.map(&mut Places)
}

/// Where a child of an image's object lies.
fn place(c: Child<Ptr>) -> Ptr {
    match c {
        Child::Scalar(word) => Ptr(word),
        Child::Obj(p) => p,
    }
}

/// The constant whose `ConstantInfo` is `c` in the graph `g`, its names, terms and counts as `g` has them. That's all that there is of it: an error where one of its objects has
/// anything else.
pub fn constant_in<G: ObjGraph>(
    g: &G,
    c: Child<G::Id>,
) -> Result<decl::ConstantInfo<Child<G::Id>, Child<G::Id>, Child<G::Id>>> {
    let (kind, info, _) = ctor_in(g, c, "a ConstantInfo", 1, 0)?;
    // how many fields its value has, and how many flags
    let (fields, flags) = match kind {
        tag::AXIOM | tag::QUOT => (1, 1),
        tag::DEFN => (4, 1),
        tag::THM => (3, 0),
        tag::OPAQUE => (3, 1),
        tag::INDUCT => (6, 3),
        tag::CTOR => (5, 1),
        tag::REC => (7, 2),
        t => return Err(corrupt(format!("a ConstantInfo with the tag {t}"))),
    };
    let one = |c, what: &str, n: usize, flags: usize| match ctor_in(g, c, what, n, flags)? {
        (0, fields, flags) => Ok((fields, flags)),
        (t, ..) => Err(corrupt(format!("{what} with the tag {t}"))),
    };
    let (v, flags) = one(info[0], "a ConstantInfo's value", fields, flags)?;
    let byte = |i: usize| flags[i];
    let flag = |i: usize| match byte(i) {
        0 => Ok(false),
        1 => Ok(true),
        b => Err(corrupt(format!("a constant's Bool {b}"))),
    };
    let (c, _) = one(v[0], "a ConstantVal", 3, 0)?;
    let cval = ConstantVal {
        name: c[0],
        level_params: list_in(g, c[1])?,
        ty: c[2],
    };
    Ok(match kind {
        tag::AXIOM => decl::ConstantInfo::Axiom(AxiomVal {
            cval,
            is_unsafe: flag(0)?,
        }),
        tag::DEFN => {
            let hints = match v[2] {
                Child::Scalar(1) => ReducibilityHints::Opaque,
                Child::Scalar(3) => ReducibilityHints::Abbrev,
                hints => match ctor_in(g, hints, "ReducibilityHints", 0, 4)? {
                    (2, _, &[a, b, c, d]) => {
                        ReducibilityHints::Regular(u32::from_le_bytes([a, b, c, d]))
                    }
                    (t, ..) => return Err(corrupt(format!("ReducibilityHints with the tag {t}"))),
                },
            };
            let safety = byte(0);
            let what = || corrupt(format!("DefinitionSafety {safety}"));
            decl::ConstantInfo::Defn(DefinitionVal {
                cval,
                value: v[1],
                hints,
                safety: DefinitionSafety::from_u8(safety).ok_or_else(what)?,
                all: list_in(g, v[3])?,
            })
        }
        tag::THM => decl::ConstantInfo::Thm(TheoremVal {
            cval,
            value: v[1],
            all: list_in(g, v[2])?,
        }),
        tag::OPAQUE => decl::ConstantInfo::Opaque(OpaqueVal {
            cval,
            value: v[1],
            is_unsafe: flag(0)?,
            all: list_in(g, v[2])?,
        }),
        tag::QUOT => {
            let kind = byte(0);
            let what = || corrupt(format!("QuotKind {kind}"));
            decl::ConstantInfo::Quot(QuotVal {
                cval,
                kind: QuotKind::from_u8(kind).ok_or_else(what)?,
            })
        }
        tag::INDUCT => decl::ConstantInfo::Induct(InductiveVal {
            cval,
            num_params: v[1],
            num_indices: v[2],
            all: list_in(g, v[3])?,
            ctors: list_in(g, v[4])?,
            num_nested: v[5],
            is_rec: flag(0)?,
            is_unsafe: flag(1)?,
            is_reflexive: flag(2)?,
        }),
        tag::CTOR => decl::ConstantInfo::Ctor(ConstructorVal {
            cval,
            induct: v[1],
            cidx: v[2],
            num_params: v[3],
            num_fields: v[4],
            is_unsafe: flag(0)?,
        }),
        _ => {
            let rule = |r| {
                let (r, _) = one(r, "a RecursorRule", 3, 0)?;
                Ok(RecursorRule {
                    ctor: r[0],
                    nfields: r[1],
                    rhs: r[2],
                })
            };
            let rules = list_in(g, v[6])?.into_iter().map(rule);
            decl::ConstantInfo::Rec(RecursorVal {
                cval,
                all: list_in(g, v[1])?,
                num_params: v[2],
                num_indices: v[3],
                num_motives: v[4],
                num_minors: v[5],
                rules: rules.collect::<Result<_>>()?,
                k: flag(0)?,
                is_unsafe: flag(1)?,
            })
        }
    })
}

/// A constructor's object in a graph: its tag, its fields and its scalars.
pub type CtorIn<'g, Id> = (u8, Vec<Child<Id>>, &'g [u8]);

/// The constructor's object `c` of `g`, `what`, which has so many fields and so many bytes of scalars, and nothing else: the rest of the word that these end in is 0, as Lean makes it, or isn't
/// there, as a Lean without the small allocator has it.
pub fn ctor_in<'g, G: ObjGraph>(
    g: &'g G,
    c: Child<G::Id>,
    what: &str,
    fields: usize,
    scalars: usize,
) -> Result<CtorIn<'g, G::Id>> {
    let (n, own) = (fields, scalars);
    match c {
        Child::Scalar(word) => Err(corrupt(format!(
            "expected {what}, found box({})",
            word >> 1
        ))),
        Child::Obj(id) => match g.node(id)? {
            Node::Ctor {
                tag,
                fields,
                scalars,
            } if fields.len() == n => {
                let room = own.next_multiple_of(8) - own;
                let is_rest = |rest: &[u8]| rest.len() <= room && rest.iter().all(|b| *b == 0);
                match scalars.split_at_checked(own) {
                    Some((its, rest)) if is_rest(rest) => Ok((tag, fields, its)),
                    _ => Err(corrupt(format!("{what} with {scalars:?} for {own} bytes"))),
                }
            }
            _ => Err(corrupt(format!("expected {what} with {n} fields"))),
        },
    }
}

/// The elements of the `List` that `c` is in `g`.
pub fn list_in<G: ObjGraph>(g: &G, mut c: Child<G::Id>) -> Result<Vec<Child<G::Id>>> {
    let mut all = Vec::new();
    while c != Child::Scalar(1) {
        let (tag, cell, _) = ctor_in(g, c, "a List", 2, 0)?;
        if tag != 1 {
            return Err(corrupt(format!("a List with the tag {tag}")));
        }
        all.push(cell[0]);
        c = cell[1];
    }
    Ok(all)
}

/// Decodes the parts of a constant ([`Decoder::constant_opts`]).
struct Decoding<'d, 'a, S: TermSink> {
    dec: &'d mut Decoder<'a, S>,
    thm_value: bool,
    /// The constant's type, which comes before its value.
    ty: Option<S::Expr>,
    proof: Option<Ptr>,
}

impl<S: TermSink> Parts<Ptr, Ptr, Ptr> for Decoding<'_, '_, S> {
    type Name = S::Name;
    type Expr = S::Expr;
    type Count = u64;
    type Error = crate::error::Error;
    fn name(&mut self, p: Ptr) -> Result<S::Name> {
        self.dec.name(p)
    }
    fn expr(&mut self, p: Ptr) -> Result<S::Expr> {
        let e = self.dec.expr(p)?;
        self.ty = Some(e);
        Ok(e)
    }
    fn value(&mut self, p: Ptr, of: Valued) -> Result<S::Expr> {
        match self.ty {
            Some(ty) if of == Valued::Theorem && !self.thm_value => {
                self.proof = Some(p);
                Ok(ty)
            }
            _ => self.dec.expr(p),
        }
    }
    fn count(&mut self, p: Ptr, _: &'static str) -> Result<u64> {
        self.dec.img.small_nat(p)
    }
}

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
            chain.push((q, o.tag(), o.field(1)?, o.scalar_u64(0)?));
            q = pre;
        }
        let mut cur = base;
        for &(q, tag, comp, holds) in chain.iter().rev() {
            cur = if tag == 1 {
                let s = self.img.str(comp)?;
                self.sink.name_str(cur, s)
            } else {
                let n = self.img.nat(comp)?;
                self.sink.name_num(cur, &n)
            };
            found("name", q, holds, self.sink.name_hash(cur))?;
            self.names.insert(q.0, cur);
        }
        Ok(cur)
    }

    /// The name at `p`, and its hash.
    fn hashed(&mut self, p: Ptr) -> Result<(S::Name, u64)> {
        let n = self.name(p)?;
        Ok((n, self.sink.name_hash(n)))
    }

    pub fn names_list(&mut self, p: Ptr) -> Result<Vec<S::Name>> {
        let ps = self.img.list(p)?;
        ps.into_iter().map(|q| self.name(q)).collect()
    }

    pub fn level(&mut self, p: Ptr) -> Result<S::Level> {
        self.level_of(p).map(|(l, _)| l)
    }

    /// The level at `p`, and the number beside it.
    fn level_of(&mut self, p: Ptr) -> Result<(S::Level, u64)> {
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
                self.levels.insert(q.0, (z, term_data::LEVEL_ZERO));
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
            let kid = |s: &Self, i: usize| -> Result<(S::Level, u64)> {
                let c = o.field(i)?;
                s.levels
                    .get(&c.0)
                    .copied()
                    .ok_or_else(|| corrupt(format!("Level child {c:?} of {q:?} not decoded")))
            };
            let (l, is) = match t {
                tag::LEVEL_ZERO => (self.sink.level_zero(), term_data::LEVEL_ZERO),
                tag::LEVEL_SUCC => {
                    let (a, d) = kid(self, 0)?;
                    (self.sink.level_succ(a), term_data::level_succ(d)?)
                }
                tag::LEVEL_MAX => {
                    let ((a, d), (b, e)) = (kid(self, 0)?, kid(self, 1)?);
                    (self.sink.level_max(a, b), term_data::level_max(d, e)?)
                }
                tag::LEVEL_IMAX => {
                    let ((a, d), (b, e)) = (kid(self, 0)?, kid(self, 1)?);
                    (self.sink.level_imax(a, b), term_data::level_imax(d, e)?)
                }
                tag::LEVEL_PARAM => {
                    let (n, h) = self.hashed(o.field(0)?)?;
                    (self.sink.level_param(n), term_data::level_param(h))
                }
                _ => {
                    let (n, h) = self.hashed(o.field(0)?)?;
                    (self.sink.level_mvar(n), term_data::level_mvar(h))
                }
            };
            found("level", q, o.scalar_u64(0)?, is)?;
            self.levels.insert(q.0, (l, is));
        }
        Ok(())
    }

    /// The levels in the list at `p`, and what they bring into the number beside a constant.
    fn level_list(&mut self, p: Ptr) -> Result<(S::Levels, Levels)> {
        if let Some(&ls) = self.level_lists.get(&p.0) {
            return Ok(ls);
        }
        let ps = self.img.list(p)?;
        let (mut v, mut words) = (Vec::with_capacity(ps.len()), Levels::NONE);
        for q in ps {
            let (l, d) = self.level_of(q)?;
            v.push(l);
            words = words.and(d);
        }
        let ls = (self.sink.levels(&v), words);
        self.level_lists.insert(p.0, ls);
        Ok(ls)
    }

    pub fn expr(&mut self, p: Ptr) -> Result<S::Expr> {
        if let Some(&(e, _)) = self.exprs.get(&p.0) {
            return Ok(e);
        }
        let base = self.stack.len();
        let r = self.expr_loop(p, base);
        self.stack.truncate(base);
        r?;
        Ok(self.exprs[&p.0].0)
    }

    /// The constants the expression at `p` refers to, as `slean_term::names_in` finds them in a decoded
    /// term (a projection's structure included), without decoding the expression: only the
    /// names of its constants (`visited`: a scratch set of objects). In the order of `slean_term::used_constants`, and as often as different objects say one.
    pub fn const_refs(
        &mut self,
        p: Ptr,
        visited: &mut slean_base::hash::table::FxHashSet<u64>,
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
                    for &i in kids.iter().rev() {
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

    /// The expression at `q`, which is `o` and whose parts are known, and the number beside it.
    fn build_expr(&mut self, q: Ptr, o: &crate::image::Obj<'_>) -> Result<(S::Expr, u64)> {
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
        let child = |s: &Self, i: usize| -> Result<(S::Expr, u64)> {
            let c = o.field(i)?;
            s.exprs
                .get(&c.0)
                .copied()
                .ok_or_else(|| corrupt(format!("Expr child {c:?} of {q:?} not decoded")))
        };
        let (e, is) = match t {
            tag::EXPR_BVAR => {
                let n = self.img.small_nat(o.field(0)?)?;
                let i = u32::try_from(n)
                    .map_err(|_| corrupt(format!("bvar index {n} at {q:?} exceeds 32 bits")))?;
                (self.sink.expr_bvar(i), term_data::expr_bvar(n)?)
            }
            tag::EXPR_FVAR => {
                let (n, h) = self.hashed(o.field(0)?)?;
                (self.sink.expr_fvar(n), term_data::expr_fvar(h))
            }
            tag::EXPR_MVAR => {
                let (n, h) = self.hashed(o.field(0)?)?;
                (self.sink.expr_mvar(n), term_data::expr_mvar(h))
            }
            tag::EXPR_SORT => {
                let (l, d) = self.level_of(o.field(0)?)?;
                (self.sink.expr_sort(l), term_data::expr_sort(d))
            }
            tag::EXPR_CONST => {
                let (n, h) = self.hashed(o.field(0)?)?;
                let (ls, words) = self.level_list(o.field(1)?)?;
                let is = term_data::expr_const(h, words);
                (self.sink.expr_const(n, ls), is)
            }
            tag::EXPR_APP => {
                let ((f, d), (a, e)) = (child(self, 0)?, child(self, 1)?);
                (self.sink.expr_app(f, a), term_data::expr_app(d, e))
            }
            tag::EXPR_LAM | tag::EXPR_FORALL => {
                let n = self.name(o.field(0)?)?;
                let ((ty, d), (body, e)) = (child(self, 1)?, child(self, 2)?);
                let b = o.scalar_u8(8)?;
                let bi = BinderInfo::from_u8(b)
                    .ok_or_else(|| corrupt(format!("binder info {b} at {q:?}")))?;
                if t == tag::EXPR_LAM {
                    let lam = self.sink.expr_lam(n, bi, ty, body);
                    (lam, term_data::expr_lam(d, e))
                } else {
                    let pi = self.sink.expr_forall(n, bi, ty, body);
                    (pi, term_data::expr_forall(d, e))
                }
            }
            tag::EXPR_LET => {
                let n = self.name(o.field(0)?)?;
                let ((ty, d), (val, e), (body, f)) =
                    (child(self, 1)?, child(self, 2)?, child(self, 3)?);
                let nd = o.scalar_bool(8)?;
                let its = self.sink.expr_let(n, ty, val, body, nd);
                let is = term_objects::expr_let((), [(); 3], nd, [d, e, f]).word;
                (its, is.expect("a term has a number beside it"))
            }
            tag::EXPR_LIT => {
                let (literal, of) = Nodes(self.img).literal(o.field(0)?)?;
                let e = match literal {
                    View::Str(s) => self.sink.expr_lit_str(s),
                    View::Nat(n) => self.sink.expr_lit_nat(&n),
                    _ => unreachable!("a literal is a number or a string"),
                };
                (e, term_data::expr_lit(of))
            }
            tag::EXPR_MDATA => {
                let m = self.mdata(o.field(0)?)?;
                let (e, d) = child(self, 1)?;
                (self.sink.expr_mdata(m, e), term_data::expr_mdata(d))
            }
            tag::EXPR_PROJ => {
                let (n, h) = self.hashed(o.field(0)?)?;
                let index = self.img.small_nat(o.field(1)?)?;
                let i = u32::try_from(index)
                    .map_err(|_| corrupt(format!("proj index {index} at {q:?} exceeds 32 bits")))?;
                let (e, d) = child(self, 2)?;
                let is = term_data::expr_proj(h, index, d);
                (self.sink.expr_proj(n, i, e), is)
            }
            _ => unreachable!(),
        };
        found("expression", q, o.scalar_u64(0)?, is)?;
        Ok((e, is))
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
        let mut parts = Decoding {
            dec: self,
            thm_value,
            ty: None,
            proof: None,
        };
        let c = constant_at(parts.dec.img, p)?.map(&mut parts)?;
        Ok((c, parts.proof))
    }

    /// Whether `p` is a `String` object (for heuristics in generic dumps).
    pub fn is_string(&self, p: Ptr) -> bool {
        !p.is_scalar() && self.img.obj(p).is_ok_and(|o| o.tag() == TAG_STRING)
    }
}
