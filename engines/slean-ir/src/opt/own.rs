//! spec 048 FR4: the ownership checker proved in Lean, in Rust: `proofs/ir-ownership/Own/Check.lean`,
//! `Body.lean` and `Explore.lean`, function by function, under their names. What the proof says of a
//! function accepted there (`Own.never_bad`): no run of it touches an object that is not there,
//! releases one that is not there, or changes one that something else holds.
//!
//! `cargo xtask oracle ir-ownership` compares the two: verdict, reason and certificate, for every
//! function of `Init` and for damaged copies of them. The same order of lists matters for that:
//! where Lean puts something in front, so does this file.

#![forbid(unsafe_code)]

mod same_loops;
pub(super) use same_loops::{Part, State, same_loops};

use std::collections::{BTreeSet, VecDeque};
use std::fmt::Write;

use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{
    Alt, Arg, Callable, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitVal, Param,
    Signature, Terminal, VarId,
};

/// The most ways into a function's join points that are followed (`Own.maxWays`).
const MAX_WAYS: usize = 512;

/// The most objects one of the states may have. A loop that makes a list longer in each round, and still knows every
/// cell of it, has one more each time and never the same state twice.
const MAX_OBJECTS: usize = 200;

/// What a constructor's cell is: its index, and its layout as one number (0 for a tagged scalar).
type Kind = (u32, u64);

type Res<T> = Result<T, String>;

/// What a variable holds (`Own.Val`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    /// A number, or a tagged scalar, with its value when it is known.
    Imm(Option<u64>),
    /// An object; or a tagged scalar not told apart from one yet.
    Ref(usize),
    /// What `isShared` answered of an object: 0 means that it has one reference.
    Flag(usize),
}

impl Val {
    fn no_flag(self) -> Val {
        match self {
            Val::Flag(_) => Val::Imm(None),
            w => w,
        }
    }
}

/// What is known of an object (`Own.Obj`).
#[derive(Clone, PartialEq, Eq, Default, Debug)]
struct Obj {
    own: u64,
    lenders: Vec<usize>,
    outer: bool,
    persistent: bool,
    immediate: bool,
    opened: bool,
    masked: Vec<u32>,
    tag: Option<Kind>,
    slots: Vec<(u32, Val)>,
}

impl Obj {
    fn base(&self) -> bool {
        self.own > 0 || self.persistent || self.outer || self.immediate
    }

    fn slot(&self, i: u32) -> Option<Val> {
        self.slots.iter().find(|s| s.0 == i).map(|s| s.1)
    }
}

/// A state on the way through a function (`Own.St`).
#[derive(Clone, Default)]
struct St {
    env: FxMap<VarId, Val>,
    /// The variables bound to a [`Val::Flag`], those since forgotten included.
    flags: Vec<VarId>,
    objs: Vec<Obj>,
    /// An opened object may be some other's lender: what [`St::tidy`] looks for.
    untidy: bool,
}

/// A state a join point is entered in: a certificate is a list of them.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Entry {
    env: Vec<(VarId, Val)>,
    objs: Vec<Obj>,
}

impl Entry {
    fn state(&self) -> St {
        St {
            env: self.env.iter().rev().copied().collect(),
            flags: self
                .env
                .iter()
                .filter(|(_, w)| matches!(w, Val::Flag(_)))
                .map(|(x, _)| *x)
                .collect(),
            objs: self.objs.clone(),
            untidy: true,
        }
    }
}

/// What makes a function's ownership hold: the states of its join points, newest first.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Certificate(Vec<(JoinPointId, Entry)>);

/// What a function called declares.
pub struct Sig {
    pub params: Vec<Param>,
    /// Compiled from C, where a constant is a call and gives what C makes.
    pub c: bool,
    /// A read of an array's element that does not count it: the element stays the array's.
    pub element: bool,
}

/// What the signature `d` of a function called says; none for a read whose result is another's.
pub fn sig(d: &Signature) -> Option<Sig> {
    let c = d.c_function();
    let element = matches!(
        c,
        Some("lean_array_fget_borrowed" | "lean_array_uget_borrowed")
    );
    (c != Some("lean_array_get_borrowed")).then(|| Sig {
        params: d.params().to_vec(),
        c: d.ext()
            .is_some_and(|e| crate::jit::c_extern_entry(e).is_some()),
        element,
    })
}

fn is_obj(t: &IrType) -> bool {
    matches!(t, IrType::Object | IrType::TObject)
}

pub fn kind(c: &CtorInfo) -> Kind {
    let layout = ((u64::from(c.size) << 16) + u64::from(c.usize) << 16) + u64::from(c.ssize) + 1;
    (c.cidx, if c.is_ref() { layout } else { 0 })
}

impl St {
    fn var(&self, x: VarId) -> Res<Val> {
        self.env
            .get(&x)
            .copied()
            .ok_or_else(|| format!("x_{x} is not bound here"))
    }

    fn arg(&self, a: &Arg) -> Res<Val> {
        match a {
            Arg::Erased => Ok(Val::Imm(Some(0))),
            Arg::Var(x) => self.var(*x),
        }
    }

    fn args(&self, ys: &[Arg]) -> Res<Vec<Val>> {
        ys.iter().map(|y| self.arg(y)).collect()
    }

    fn bind(&mut self, x: VarId, w: Val) {
        if matches!(w, Val::Flag(_)) {
            self.flags.push(x);
        }
        self.env.insert(x, w);
    }

    fn push(&mut self, o: Obj) -> Val {
        self.objs.push(o);
        Val::Ref(self.objs.len() - 1)
    }

    /// Whether `s` is there for certain, `but` counting as nothing's holder.
    fn alive_but(&self, s: usize, but: Option<usize>) -> bool {
        let mut seen = FxSet::default();
        let mut todo = vec![s];
        while let Some(s) = todo.pop() {
            let o = &self.objs[s];
            if Some(s) == but {
                if o.persistent || o.outer || o.immediate {
                    return true;
                }
            } else if o.base() {
                return true;
            } else if seen.insert(s) {
                todo.extend(&o.lenders);
            }
        }
        false
    }

    fn alive(&self, s: usize) -> bool {
        self.alive_but(s, None)
    }

    fn alive_v(&self, w: Val) -> bool {
        match w {
            Val::Ref(s) => self.alive(s),
            _ => true,
        }
    }

    /// Whether nothing but the reference the function holds is known to keep `s` alive.
    fn alone(&self, s: usize) -> bool {
        !self.objs[s]
            .lenders
            .iter()
            .any(|&l| self.alive_but(l, Some(s)))
    }

    /// Forgets what `isShared` answered: a count may change.
    fn no_flags(&mut self) {
        for x in self.flags.drain(..) {
            if let Some(w) = self.env.get_mut(&x) {
                *w = w.no_flag();
            }
        }
    }

    /// An opened object keeps nothing alive for others: its fields may change.
    fn tidy(&mut self) {
        if std::mem::take(&mut self.untidy) {
            self.tidy_all();
        }
    }

    fn tidy_all(&mut self) {
        let opened: Vec<bool> = self.objs.iter().map(|o| o.opened).collect();
        if opened.contains(&true) {
            for o in &mut self.objs {
                o.lenders.retain(|&l| !opened[l]);
            }
        }
    }

    /// Field `i` of the opened `s` is the object's again, with the reference in it.
    fn give_back(&mut self, s: usize, i: u32) -> Res<()> {
        if !self.objs[s].opened {
            return Err("an object holds itself".into());
        }
        match self.objs[s].slot(i) {
            Some(Val::Ref(r)) => {
                if r == s {
                    return Err("an object holds itself".into());
                }
                let q = &mut self.objs[r];
                if !(q.immediate || q.persistent) {
                    if q.opened || q.own == 0 {
                        return Err(format!(
                            "field {i} of an object was given away, and it is used whole"
                        ));
                    }
                    q.own -= 1;
                    q.lenders.insert(0, s);
                }
            }
            Some(Val::Imm(_)) => {}
            _ => {
                return Err(format!(
                    "field {i} of an object holds nothing, and it is used whole"
                ));
            }
        }
        self.objs[s].masked.retain(|&k| k != i);
        Ok(())
    }

    /// Puts the references of its lent fields back into `s`, which others may now see.
    fn close(&mut self, n: usize, s: usize) -> Res<()> {
        let n = n.checked_sub(1).ok_or("nested too deep")?;
        if self.objs[s].opened {
            self.close_fields(n, s)?;
            if !self.objs[s].masked.is_empty() {
                return Err("fields left open".into());
            }
            self.objs[s].opened = false;
        }
        Ok(())
    }

    fn close_fields(&mut self, mut n: usize, s: usize) -> Res<()> {
        for i in self.objs[s].masked.clone() {
            n = n.checked_sub(1).ok_or("nested too deep")?;
            let m = n.checked_sub(1).ok_or("nested too deep")?;
            if let Some(Val::Ref(r)) = self.objs[s].slot(i) {
                self.close(m, r)?;
            }
            self.give_back(s, i)?;
        }
        n.checked_sub(1).ok_or("nested too deep")?;
        Ok(())
    }

    fn close_v(&mut self, w: Val) -> Res<()> {
        match w {
            Val::Ref(s) => self.close(4 * self.objs.len() + 300, s),
            _ => Ok(()),
        }
    }

    /// `s` has one reference, the function's: the function holds those in its known fields too.
    fn open(&mut self, s: usize) {
        let mut seen = FxSet::default();
        let mut slots = Vec::new();
        for &(i, w) in &self.objs[s].slots {
            let live = match w {
                Val::Ref(r) => r != s && self.alive(r),
                Val::Imm(_) => true,
                Val::Flag(_) => false,
            };
            if !seen.contains(&i) {
                seen.insert(i);
                if live {
                    slots.push((i, w));
                }
            }
        }
        for (_, w) in &slots {
            if let Val::Ref(r) = w {
                let q = &mut self.objs[*r];
                if !(q.immediate || q.persistent) {
                    q.own += 1;
                }
            }
        }
        let o = &mut self.objs[s];
        o.opened = true;
        o.masked = slots.iter().map(|k| k.0).collect();
        o.slots = slots;
        self.tidy_all();
    }

    /// Gives one reference of `w` away.
    fn consume(&mut self, w: Val) -> Res<()> {
        if let Val::Ref(s) = w {
            self.close_v(w)?;
            let o = &mut self.objs[s];
            if !(o.immediate || o.persistent) {
                o.own = o
                    .own
                    .checked_sub(1)
                    .ok_or("given away, and it is only borrowed")?;
            }
        }
        Ok(())
    }

    /// What a call returns: a new object, or a number.
    fn result(&mut self, obj: bool, o: Obj) -> Val {
        if obj { self.push(o) } else { Val::Imm(None) }
    }

    fn call(&mut self, sig: &Sig, ys: &[Arg]) -> Res<()> {
        let vs = self.args(ys)?;
        if sig.params.len() != ys.len() {
            return Err("called with another number of arguments".into());
        }
        self.no_flags();
        let given = |borrow: bool| {
            let of = sig.params.iter().zip(&vs);
            of.filter(move |(p, _)| is_obj(&p.ty) && p.borrow == borrow)
                .map(|(_, w)| *w)
        };
        for w in given(true) {
            self.close_v(w)?;
        }
        for w in given(false) {
            self.consume(w)?;
        }
        self.tidy();
        if given(true).all(|w| self.alive_v(w)) {
            Ok(())
        } else {
            Err("an argument is borrowed after it may have been freed".into())
        }
    }

    /// The object `x` holds, which may be changed: the function holds the one reference to it.
    fn own1(&self, x: VarId) -> Res<usize> {
        match self.var(x)? {
            Val::Ref(s) if self.objs[s].opened => Ok(s),
            Val::Ref(_) => Err(format!("x_{x} is changed, and something else may hold it")),
            _ => Err(format!("x_{x}, not an object, is changed")),
        }
    }
}

/// A new object of constructor `c`, or the tagged scalar of one without fields.
fn new_object(t: Kind, vs: &[Val]) -> Obj {
    Obj {
        own: 1,
        opened: true,
        masked: (0..vs.len() as u32).collect(),
        tag: Some(t),
        slots: (0..).zip(vs.iter().map(|w| w.no_flag())).collect(),
        ..Obj::default()
    }
}

struct Block<'a> {
    j: JoinPointId,
    params: &'a [Param],
    body: &'a FnBody,
}

/// The join points of a body, those of its blocks and alternatives included (`Own.blocksB`).
fn blocks<'a>(b: &'a FnBody, out: &mut Vec<Block<'a>>) {
    for i in &b.instrs {
        if let Instr::Jdecl(j, params, body) = i {
            out.push(Block {
                j: *j,
                params,
                body,
            });
            blocks(body, out);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            blocks(alt_body(a), out);
        }
    }
}

fn alt_body(a: &Alt) -> &FnBody {
    match a {
        Alt::Ctor(_, b) | Alt::Default(b) => b,
    }
}

struct Checker<'a> {
    blocks: Vec<Block<'a>>,
    at: FxMap<JoinPointId, usize>,
    sigs: &'a dyn Fn(&Name) -> Option<Sig>,
    known: std::cell::RefCell<FxMap<Name, Option<std::rc::Rc<Sig>>>>,
}

impl<'a> Checker<'a> {
    fn sig(&self, f: &Name) -> Res<std::rc::Rc<Sig>> {
        self.known
            .borrow_mut()
            .entry(f.clone())
            .or_insert_with(|| (self.sigs)(f).map(std::rc::Rc::new))
            .clone()
            .ok_or_else(|| format!("no signature of {f}"))
    }

    fn block(&self, j: JoinPointId) -> Res<&Block<'a>> {
        let b = self.at.get(&j).ok_or_else(|| format!("no block {j}"))?;
        Ok(&self.blocks[*b])
    }

    /// What `let x : ty := e` does, and what `x` then holds.
    fn expr(&self, p: &mut St, ty: &IrType, e: &Expr) -> Res<Val> {
        let obj = is_obj(ty);
        Ok(match e {
            Expr::Ctor(c, _) if !c.is_ref() => Val::Imm(Some(u64::from(c.cidx))),
            Expr::Ctor(c, ys) => {
                let vs = p.args(ys)?;
                p.push(new_object(kind(c), &vs))
            }
            // (Lowered without a write of the tag, the cell would keep its own.)
            Expr::Reuse(_, _, false, _) => return Err("reuse that keeps a tag".into()),
            Expr::Reuse(x, c, true, ys) => {
                let vs = p.args(ys)?;
                let new = new_object(kind(c), &vs);
                if let Val::Ref(s) = p.var(*x)?
                    && !p.objs[s].immediate
                {
                    let o = &p.objs[s];
                    if !o.opened {
                        return Err(format!(
                            "the cell of x_{x} is written, and something else may hold it"
                        ));
                    }
                    if o.tag.is_none_or(|k| k.1 != kind(c).1) {
                        return Err(format!("the cell of x_{x} may be of another size"));
                    }
                    p.no_flags();
                    p.tidy();
                    p.objs[s] = Obj::default();
                }
                p.push(new)
            }
            Expr::Reset(..) => return Err("reset".into()),
            Expr::Proj(i, x) => self.proj(p, *i, *x, obj)?,
            Expr::UProj(_, x) | Expr::SProj(_, _, x) | Expr::Unbox(x) => {
                if !p.alive_v(p.var(*x)?) {
                    return Err(format!("x_{x} is read after it may have been freed"));
                }
                Val::Imm(None)
            }
            Expr::Fap(f, ys) if ys.is_empty() => {
                if self.sig(f).is_ok_and(|s| s.c) {
                    return Err(format!("no signature of {f}"));
                }
                let o = Obj {
                    persistent: true,
                    ..Obj::default()
                };
                p.result(obj, o)
            }
            Expr::Fap(f, ys) => {
                if let Some(x) = self.element_of(f, ys) {
                    return self.element(p, x, obj);
                }
                let sig = self.sig(f)?;
                if sig.element {
                    return Err(format!(
                        "{f} is given something else than an array's element"
                    ));
                }
                p.call(&sig, ys)?;
                let own = Obj {
                    own: 1,
                    ..Obj::default()
                };
                p.result(obj, own)
            }
            Expr::Pap(_, ys) => {
                let vs = p.args(ys)?;
                p.no_flags();
                for w in vs {
                    p.consume(w)?;
                }
                p.tidy();
                p.push(Obj {
                    own: 1,
                    ..Obj::default()
                })
            }
            Expr::Ap(f, ys) => {
                let mut vs = vec![p.var(*f)?];
                vs.extend(p.args(ys)?);
                p.no_flags();
                for w in vs {
                    p.consume(w)?;
                }
                p.tidy();
                let own = Obj {
                    own: 1,
                    ..Obj::default()
                };
                p.result(obj, own)
            }
            Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, _) => Val::Imm(None),
            Expr::Lit(LitVal::Num(n), _) if !obj || n.to_u64().is_some_and(|n| n < 1 << 63) => {
                Val::Imm(n.to_u64())
            }
            Expr::Box(..) | Expr::Lit(..) => p.push(Obj {
                own: 1,
                ..Obj::default()
            }),
            Expr::IsShared(x) => match p.var(*x)? {
                Val::Ref(s) if p.objs[s].immediate => {
                    return Err("a tagged scalar is asked whether it is shared".into());
                }
                Val::Ref(s) if !p.alive(s) => {
                    return Err(format!("x_{x} is read after it may have been freed"));
                }
                Val::Ref(s) if p.objs[s].opened => Val::Imm(Some(0)),
                Val::Ref(s) => Val::Flag(s),
                _ => {
                    return Err(format!(
                        "x_{x}, not an object, is asked whether it is shared"
                    ));
                }
            },
        })
    }

    /// The array one of whose elements `f` reads without counting it.
    fn element_of(&self, f: &Name, ys: &[Arg]) -> Option<VarId> {
        match ys {
            [_, Arg::Var(x), _, _] if self.sig(f).is_ok_and(|s| s.element) => Some(*x),
            _ => None,
        }
    }

    fn proj(&self, p: &mut St, i: u32, x: VarId, obj: bool) -> Res<Val> {
        let Val::Ref(s) = p.var(x)? else {
            return Err(format!("field {i} of x_{x}, not an object, is read"));
        };
        let o = &p.objs[s];
        if o.immediate {
            return Err(format!("field {i} of a tagged scalar is read"));
        }
        if !p.alive(s) {
            return Err(format!(
                "field {i} of x_{x} is read after it may have been freed"
            ));
        }
        if let Some(w) = o.slot(i) {
            return Ok(w);
        }
        if !obj {
            p.objs[s].slots.insert(0, (i, Val::Imm(None)));
            return Ok(Val::Imm(None));
        }
        let new = Val::Ref(p.objs.len());
        let field = if o.persistent {
            Obj {
                persistent: true,
                ..Obj::default()
            }
        } else if o.opened {
            if o.masked.contains(&i) {
                return Err(format!("field {i} of x_{x} was given away"));
            }
            p.objs[s].masked.insert(0, i);
            Obj {
                own: 1,
                ..Obj::default()
            }
        } else if o.outer {
            Obj {
                outer: true,
                ..Obj::default()
            }
        } else {
            Obj {
                lenders: vec![s],
                ..Obj::default()
            }
        };
        p.objs[s].slots.insert(0, (i, new));
        Ok(p.push(field))
    }

    fn element(&self, p: &mut St, x: VarId, obj: bool) -> Res<Val> {
        let w = p.var(x)?;
        let Val::Ref(s) = w else {
            return Err(format!("an element of x_{x}, not an object, is read"));
        };
        p.close_v(w)?;
        p.tidy();
        if !p.alive(s) {
            return Err(format!(
                "an element of x_{x} is read after it may have been freed"
            ));
        }
        let o = &p.objs[s];
        let element = if o.persistent {
            Obj {
                persistent: true,
                ..Obj::default()
            }
        } else if o.outer {
            Obj {
                outer: true,
                ..Obj::default()
            }
        } else {
            Obj {
                lenders: vec![s],
                ..Obj::default()
            }
        };
        Ok(p.result(obj, element))
    }

    fn step(&self, p: &mut St, i: &Instr) -> Res<()> {
        match i {
            Instr::Vdecl(x, ty, e) => {
                p.tidy();
                let w = self.expr(p, ty, e)?;
                p.bind(*x, w);
            }
            Instr::Jdecl(..) => {}
            Instr::Set(x, i, y) => {
                let s = p.own1(*x)?;
                let w = p.arg(y)?;
                p.no_flags();
                p.tidy();
                let o = &mut p.objs[s];
                if !o.masked.contains(i) {
                    o.masked.insert(0, *i);
                }
                o.slots.retain(|k| k.0 != *i);
                o.slots.insert(0, (*i, w.no_flag()));
            }
            Instr::SetTag(x, k) => {
                let s = p.own1(*x)?;
                p.no_flags();
                p.tidy();
                let o = &mut p.objs[s];
                o.tag = o.tag.map(|t| (*k, t.1));
            }
            Instr::USet(x, _, _) | Instr::SSet(x, ..) => {
                p.own1(*x)?;
            }
            Instr::Inc { x, n, .. } => {
                let w = p.var(*x)?;
                if let Val::Ref(s) = w
                    && !(p.objs[s].immediate || p.objs[s].persistent)
                {
                    p.no_flags();
                    p.close_v(w)?;
                    p.tidy();
                    if !p.alive(s) {
                        return Err(format!("x_{x} is counted after it may have been freed"));
                    }
                    p.objs[s].own += u64::from(*n);
                }
            }
            Instr::Dec { x, n, .. } => {
                let w = p.var(*x)?;
                p.no_flags();
                for _ in 0..*n {
                    p.consume(w)?;
                }
                p.tidy();
            }
            Instr::Del(x) => {
                if let Val::Ref(s) = p.var(*x)?
                    && !p.objs[s].immediate
                {
                    if !p.objs[s].opened {
                        return Err(format!("x_{x} is freed, and something else may hold it"));
                    }
                    p.no_flags();
                    p.tidy();
                    p.objs[s] = Obj::default();
                }
            }
        }
        Ok(())
    }

    /// What an alternative for constructor `k` knows of `x`: a state, or that it is not entered.
    fn enter_ctor(&self, mut p: St, x: VarId, w: Val, c: &CtorInfo) -> Res<Option<St>> {
        let (k, is_ref) = (kind(c), c.is_ref());
        Ok(match w {
            Val::Imm(Some(n)) => (k == (n as u32, 0) && n < 1 << 32 && !is_ref).then_some(p),
            Val::Imm(None) if is_ref => None,
            Val::Imm(None) => {
                p.bind(x, Val::Imm(Some(u64::from(k.0))));
                Some(p)
            }
            Val::Flag(_) if is_ref => None,
            Val::Flag(s) => {
                p.bind(x, Val::Imm(Some(u64::from(k.0))));
                let o = &p.objs[s];
                if k.0 != 0 || o.opened {
                    Some(p)
                } else if o.persistent || o.own >= 2 {
                    None
                } else if o.own == 1 {
                    // alive for another reason: then it has a second reference
                    p.alone(s).then(|| {
                        p.open(s);
                        p
                    })
                } else {
                    Some(p)
                }
            }
            Val::Ref(s) => {
                if !p.alive(s) {
                    return Err(format!("x_{x} is read after it may have been freed"));
                }
                let o = &mut p.objs[s];
                match o.tag {
                    Some(n) => (n == k && is_ref != o.immediate).then_some(p),
                    None if o.immediate && is_ref => None,
                    None if o.immediate || is_ref => {
                        o.tag = Some(k);
                        Some(p)
                    }
                    None if o.opened => None,
                    None => {
                        o.immediate = true;
                        o.own = 0;
                        o.tag = Some(k);
                        Some(p)
                    }
                }
            }
        })
    }

    fn enter(&self, p: St, x: VarId, w: Val, names: &[u32], a: &Alt) -> Res<Option<St>> {
        let Alt::Default(_) = a else {
            let Alt::Ctor(c, _) = a else { unreachable!() };
            return self.enter_ctor(p, x, w, c);
        };
        let named = |n: u64| names.iter().any(|&k| u64::from(k) == n);
        Ok(match w {
            Val::Imm(Some(n)) => (!named(n)).then_some(p),
            Val::Imm(None) => Some(p),
            Val::Flag(_) if named(0) && named(1) => None,
            Val::Flag(_) if named(1) => {
                let zero = CtorInfo {
                    name: Name::anonymous(),
                    cidx: 0,
                    size: 0,
                    usize: 0,
                    ssize: 0,
                };
                return self.enter_ctor(p, x, w, &zero);
            }
            Val::Flag(_) => Some(p),
            Val::Ref(s) => {
                if !p.alive(s) {
                    return Err(format!("x_{x} is read after it may have been freed"));
                }
                p.objs[s]
                    .tag
                    .is_none_or(|n| !named(u64::from(n.0)))
                    .then_some(p)
            }
        })
    }

    /// Walks `b` from `p`; `jump` takes the state at each jump, its arguments bound.
    fn walk(
        &self,
        mut p: St,
        b: &FnBody,
        jump: &mut dyn FnMut(JoinPointId, St) -> Res<()>,
    ) -> Res<()> {
        for i in &b.instrs {
            self.step(&mut p, i)?;
        }
        match &b.term {
            Terminal::Unreachable => Ok(()),
            Terminal::Ret(a) => {
                let w = p.arg(a)?;
                p.no_flags();
                p.consume(w)?;
                if p.objs.iter().any(|o| o.opened) {
                    return Err("an object is left with its fields taken out".into());
                }
                Ok(())
            }
            Terminal::Jmp(j, ys) => {
                let b = self.block(*j)?;
                let vs = p.args(ys)?;
                if b.params.len() != ys.len() {
                    return Err(format!("block {j} takes another number of arguments"));
                }
                for (q, w) in b.params.iter().zip(vs) {
                    p.bind(q.x, w);
                }
                jump(*j, p)
            }
            Terminal::Case { x, alts, .. } => {
                let w = p.var(*x)?;
                if !p.alive_v(w) {
                    return Err(format!("case on x_{x} after it may have been freed"));
                }
                let names: Vec<u32> = alts
                    .iter()
                    .filter_map(|a| match a {
                        Alt::Ctor(c, _) => Some(c.cidx),
                        Alt::Default(_) => None,
                    })
                    .collect();
                for a in alts {
                    if let Some(q) = self.enter(p.clone(), *x, w, &names, a)? {
                        self.walk(q, alt_body(a), jump)?;
                    }
                }
                Ok(())
            }
        }
    }

    /// The free variables of each block, those of the blocks it jumps to included.
    fn frees(&self) -> Vec<Vec<VarId>> {
        let mut m: Vec<Vec<VarId>> = vec![Vec::new(); self.blocks.len()];
        loop {
            let next: Vec<Vec<VarId>> = self
                .blocks
                .iter()
                .map(|b| {
                    let mut bound: Vec<VarId> = b.params.iter().map(|p| p.x).collect();
                    let mut acc = BTreeSet::new();
                    self.free_in(&m, b.body, &mut bound.drain(..).collect(), &mut acc);
                    acc.into_iter().collect()
                })
                .collect();
            if next == m {
                return m;
            }
            m = next;
        }
    }

    fn free_in(
        &self,
        m: &[Vec<VarId>],
        b: &FnBody,
        bound: &mut FxSet<VarId>,
        acc: &mut BTreeSet<VarId>,
    ) {
        let mut new = Vec::new();
        for i in &b.instrs {
            if let Instr::Jdecl(..) = i {
                continue;
            }
            self.uses(i, &mut |x| {
                if !bound.contains(&x) {
                    acc.insert(x);
                }
            });
            if let Instr::Vdecl(x, ..) = i
                && bound.insert(*x)
            {
                new.push(*x);
            }
        }
        let mut add = |x: VarId| {
            if !bound.contains(&x) {
                acc.insert(x);
            }
        };
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                add(*x);
                for a in alts {
                    self.free_in(m, alt_body(a), bound, acc);
                }
            }
            Terminal::Ret(a) => arg_var(a).into_iter().for_each(add),
            Terminal::Jmp(j, ys) => {
                ys.iter().filter_map(arg_var).for_each(&mut add);
                if let Some(b) = self.at.get(j) {
                    m[*b].iter().copied().for_each(add);
                }
            }
            Terminal::Unreachable => {}
        }
        for x in new {
            bound.remove(&x);
        }
    }

    /// The variables `i` reads or changes, numbers written into a cell or a box left out: no
    /// object is among them.
    fn uses(&self, i: &Instr, f: &mut dyn FnMut(VarId)) {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Fap(g, ys) if self.element_of(g, ys).is_some() => {
                    self.element_of(g, ys).into_iter().for_each(f);
                }
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => {
                    ys.iter().filter_map(arg_var).for_each(f);
                }
                Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                    f(*x);
                    ys.iter().filter_map(arg_var).for_each(f);
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(IrType::UInt8 | IrType::UInt16 | IrType::UInt32, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => f(*x),
                Expr::Box(..) | Expr::Lit(..) => {}
            },
            Instr::Set(x, _, y) => {
                f(*x);
                arg_var(y).into_iter().for_each(f);
            }
            Instr::USet(x, ..)
            | Instr::SSet(x, ..)
            | Instr::SetTag(x, _)
            | Instr::Inc { x, .. }
            | Instr::Dec { x, .. }
            | Instr::Del(x) => f(*x),
            Instr::Jdecl(..) => {}
        }
    }
}

fn arg_var(a: &Arg) -> Option<VarId> {
    match a {
        Arg::Var(x) => Some(*x),
        Arg::Erased => None,
    }
}

/// Whether what `w` says, of `p`, gives what `v` says, of an entry whose object `t` is `p`'s `m[t]`.
fn val_le(p: &St, m: &[usize], w: Val, v: Val) -> bool {
    match (w, v) {
        (Val::Imm(_) | Val::Flag(_), Val::Imm(None)) => true,
        (Val::Imm(k), Val::Imm(l)) => k == l,
        (Val::Ref(s), Val::Imm(None)) => p.objs[s].immediate,
        (Val::Ref(s), Val::Ref(t)) | (Val::Flag(s), Val::Flag(t)) => m.get(t) == Some(&s),
        _ => false,
    }
}

/// Whether `s` is kept alive by `l`, through others perhaps.
fn lends_to(p: &St, l: usize, s: usize) -> bool {
    let mut seen = FxSet::default();
    let mut todo = vec![s];
    while let Some(s) = todo.pop() {
        for &k in &p.objs[s].lenders {
            if k == l {
                return true;
            }
            if seen.insert(k) {
                todo.push(k);
            }
        }
    }
    false
}

fn obj_le(p: &St, m: &[usize], s: usize, v: &Obj) -> bool {
    let o = &p.objs[s];
    v.own <= o.own
        && (!v.persistent || o.persistent)
        && (!v.outer || o.outer || o.persistent)
        && (!v.immediate || o.immediate)
        && v.opened == o.opened
        && (!v.opened || v.own > 0)
        && v.masked == o.masked
        && (v.tag.is_none() || v.tag == o.tag)
        && (!o.immediate || v.immediate || v.tag.is_none())
        && v.slots
            .iter()
            .all(|&(i, w)| o.slot(i).is_some_and(|u| val_le(p, m, u, w)))
        && v.lenders
            .iter()
            .all(|&l| m.get(l).is_some_and(|&l| lends_to(p, l, s)))
}

/// Whether state `p` is one that `q` tells of, whose object `t` is `p`'s object `m[t]`.
fn entails(p: &St, q: &Entry, m: &[usize]) -> bool {
    let mut seen = FxSet::default();
    m.len() == q.objs.len()
        && m.iter().all(|&s| s < p.objs.len() && seen.insert(s))
        && q.env
            .iter()
            .all(|(x, v)| p.env.get(x).is_some_and(|&w| val_le(p, m, w, *v)))
        // an opened object is not forgotten: nothing could put its fields back
        && (0..p.objs.len()).all(|s| !p.objs[s].opened || seen.contains(&s))
        && (0..q.objs.len()).all(|t| obj_le(p, m, m[t], &q.objs[t]))
}

/// A guess at `m`, checked by [`entails`].
fn guess(p: &St, q: &Entry) -> Vec<usize> {
    let mut m: Vec<Option<usize>> = vec![None; q.objs.len()];
    let mut work: VecDeque<(Val, Val)> = q
        .env
        .iter()
        .filter_map(|(x, v)| Some((*p.env.get(x)?, *v)))
        .collect();
    for _ in 0..20 * (q.objs.len() + q.env.len()) + 200 {
        let (s, t) = match work.pop_front() {
            None => break,
            Some((Val::Ref(s), Val::Ref(t)) | (Val::Flag(s), Val::Flag(t))) => (s, t),
            Some(_) => continue,
        };
        if m[t].is_some() {
            continue;
        }
        m[t] = Some(s);
        let (o, v) = (&p.objs[s], &q.objs[t]);
        work.extend(v.slots.iter().filter_map(|&(i, w)| Some((o.slot(i)?, w))));
        if v.lenders.len() == o.lenders.len() {
            let both = o.lenders.iter().zip(&v.lenders);
            work.extend(both.map(|(&a, &b)| (Val::Ref(a), Val::Ref(b))));
        }
    }
    m.into_iter().map(|s| s.unwrap_or(p.objs.len())).collect()
}

/// The state a block that uses the variables `keep` is entered in, its objects numbered in order.
fn norm(p: &St, keep: impl Iterator<Item = VarId>) -> Entry {
    let env: Vec<(VarId, Val)> = keep.filter_map(|x| Some((x, *p.env.get(&x)?))).collect();
    let direct: FxSet<usize> = env
        .iter()
        .filter_map(|(_, w)| match w {
            Val::Ref(s) => Some(*s),
            _ => None,
        })
        .collect();
    fn lift(p: &St, direct: &FxSet<usize>, n: usize, l: usize, out: &mut Vec<usize>) {
        if n == 0 {
            return;
        }
        let o = &p.objs[l];
        if direct.contains(&l) || o.base() || o.opened {
            if !out.contains(&l) {
                out.push(l);
            }
        } else {
            for &k in &o.lenders {
                lift(p, direct, n - 1, k, out);
            }
        }
    }
    let trim = |s: usize| {
        let mut o = p.objs[s].clone();
        let mut lenders = Vec::new();
        for &l in &o.lenders {
            lift(p, &direct, 20, l, &mut lenders);
        }
        o.lenders = lenders;
        if !o.opened {
            o.slots
                .retain(|(_, w)| matches!(w, Val::Ref(t) if direct.contains(t)));
        }
        o
    };
    let mut num: FxMap<usize, usize> = FxMap::default();
    let mut objs = Vec::new();
    let mut work: VecDeque<usize> = env
        .iter()
        .filter_map(|(_, w)| match w {
            Val::Ref(s) | Val::Flag(s) => Some(*s),
            Val::Imm(_) => None,
        })
        .collect();
    while let Some(s) = work.pop_front() {
        if num.contains_key(&s) {
            continue;
        }
        num.insert(s, objs.len());
        let o = trim(s);
        work.extend(o.slots.iter().filter_map(|(_, w)| match w {
            Val::Ref(t) => Some(*t),
            _ => None,
        }));
        work.extend(&o.lenders);
        objs.push(o);
    }
    let ren = |w: Val| match w {
        Val::Ref(s) => Val::Ref(num.get(&s).copied().unwrap_or(0)),
        Val::Flag(s) => Val::Flag(num.get(&s).copied().unwrap_or(0)),
        w => w,
    };
    for o in &mut objs {
        for l in &mut o.lenders {
            *l = num[l];
        }
        o.lenders.sort_unstable();
        for (_, w) in &mut o.slots {
            *w = ren(*w);
        }
        o.slots.sort_by_key(|k| k.0);
    }
    Entry {
        env: env.into_iter().map(|(x, w)| (x, ren(w))).collect(),
        objs,
    }
}

/// What is known when a function starts.
fn start(params: &[Param]) -> St {
    let mut p = St::default();
    for q in params {
        let w = if is_obj(&q.ty) {
            p.push(Obj {
                own: u64::from(!q.borrow),
                outer: q.borrow,
                ..Obj::default()
            })
        } else {
            Val::Imm(None)
        };
        p.bind(q.x, w);
    }
    p
}

/// The certificate that `d` counts its references right, or why there is none. `sigs`: what a function
/// it calls declares; none for one whose result is not its caller's.
pub fn certify(d: &Decl, sigs: &dyn Fn(&Name) -> Option<Sig>) -> Result<Certificate, String> {
    let Decl::Fdecl { params, body, .. } = d else {
        return Err("no code".into());
    };
    let mut bs = Vec::new();
    blocks(body, &mut bs);
    let mut at = FxMap::default();
    for (k, b) in bs.iter().enumerate() {
        // (`Own.distinct`: the proof takes the first of two, slean's lowering the one in scope.)
        if at.insert(b.j, k).is_some() {
            return Err("two blocks have one number".into());
        }
    }
    let c = Checker {
        blocks: bs,
        at,
        sigs,
        known: Default::default(),
    };
    // Finds the states (`Own.explore`; not proved, and need not be).
    let frees = c.frees();
    let mut found: Vec<(JoinPointId, Entry)> = Vec::new();
    let mut work: VecDeque<(JoinPointId, St)> = VecDeque::new();
    let mut ways = Vec::new();
    c.walk(start(params), body, &mut |j, p| {
        ways.push((j, p));
        Ok(())
    })?;
    work.extend(ways.drain(..));
    let mut n = 0;
    while let Some((j, p)) = work.pop_front() {
        n += 1;
        if n > MAX_WAYS {
            return Err("too many ways into its blocks".into());
        }
        let known = found
            .iter()
            .rev()
            .any(|(k, q)| *k == j && entails(&p, q, &guess(&p, q)));
        if known {
            continue;
        }
        let k = c.at[&j];
        let b = &c.blocks[k];
        let q = norm(
            &p,
            b.params.iter().map(|p| p.x).chain(frees[k].iter().copied()),
        );
        if q.state().objs.len() > MAX_OBJECTS {
            return Err("too many objects at a block".into());
        }
        c.walk(q.state(), b.body, &mut |j, p| {
            ways.push((j, p));
            Ok(())
        })?;
        for w in ways.drain(..).rev() {
            work.push_front(w);
        }
        found.push((j, q));
    }
    found.reverse();
    // Checks that they are enough (`Own.certified`, the part that is proved).
    let mut jump = |j: JoinPointId, p: St| {
        if found
            .iter()
            .any(|(k, q)| *k == j && entails(&p, q, &guess(&p, q)))
        {
            Ok(())
        } else {
            Err(format!(
                "no state of the certificate at a jump to block {j}"
            ))
        }
    };
    c.walk(start(params), body, &mut jump)?;
    for (j, q) in &found {
        c.walk(q.state(), c.block(*j)?.body, &mut jump)?;
    }
    Ok(Certificate(found))
}

impl std::fmt::Display for Certificate {
    /// As `Own.printCertificate` writes it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let val = |w: &Val| match w {
            Val::Imm(None) => "?".to_string(),
            Val::Imm(Some(n)) => format!("{n}"),
            Val::Ref(s) => format!("r{s}"),
            Val::Flag(s) => format!("f{s}"),
        };
        for (j, q) in &self.0 {
            write!(f, "[{j}")?;
            for (x, w) in &q.env {
                write!(f, " {x}={}", val(w))?;
            }
            for o in &q.objs {
                let mut s = String::new();
                for (c, b) in [
                    ('o', o.outer),
                    ('p', o.persistent),
                    ('i', o.immediate),
                    ('u', o.opened),
                ] {
                    if b {
                        s.push(c);
                    }
                }
                for l in &o.lenders {
                    let _ = write!(s, " l{l}");
                }
                for i in &o.masked {
                    let _ = write!(s, " m{i}");
                }
                if let Some((k, z)) = o.tag {
                    let _ = write!(s, " t{k}.{z}");
                }
                for (i, w) in &o.slots {
                    let _ = write!(s, " {i}:{}", val(w));
                }
                write!(f, " ({}{s})", o.own)?;
            }
            f.write_str("]")?;
        }
        Ok(())
    }
}
