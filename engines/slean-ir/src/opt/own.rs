//! spec 048 FR4: the ownership checker proved in Lean, in Rust: `proofs/ir-ownership/Own/Check.lean` and
//! `Body.lean`, function by function, under their names. What the proof says of a program of functions
//! accepted there (`Own.never_bad`): no run of it touches an object that is not there, releases one that is
//! not there, or changes one that something else holds; and what is given to a parameter that a function promises
//! to leave untouched is the same after the call (`Own.left_untouched`).
//!
//! [`certify`] gives with each yes the states it found, and `cargo xtask oracle ir-ownership` has the proved
//! checker go through them, for every function of `Init` and for damaged copies of them. What the proof takes as
//! given is asked beside it (`own/fits.rs`).

#![forbid(unsafe_code)]

mod fits;
mod inlined;
mod same_code;
mod taken;
mod unmade;
use fits::Types;
pub use inlined::Found;
pub(super) use inlined::inlined;
pub use same_code::Granted;
pub(super) use same_code::{Meets, Part, State, compared, same_code};
pub use taken::{Found as FoundTaken, Placed, Site, Slot, Take, answer, taken, write};
pub use unmade::{Closure, Copied, LeftOut, is_a_closures, stands_for};
pub(super) use unmade::{unmade, unmade_copy};

use std::collections::{BTreeSet, VecDeque};
use std::rc::Rc;

use crate::c_fn::{CFn, Counts, Element};
use crate::c_types;
use crate::code::{FxMap, FxSet};
use crate::field_reads::Reads;
use crate::name::Name;
use crate::types::{
    Alt, Arg, Callable, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, Left, LitVal,
    Param, Signature, Terminal, VarId,
};

/// The most states that a function's join points may be entered in. Most need one or two each; a function that
/// may write each new object into a cell has two ways on behind every such place.
const MAX_STATES: usize = 1024;

/// Why there's no answer where they'd be more.
pub const TOO_MANY_WAYS: &str = "too many ways into its blocks";

/// The most objects one of the states may have. A loop that makes a list longer in each round, and still knows every
/// cell of it, has one more each time and never the same state twice. (What makes one text of many parts has one for each: of a derived `Repr` of 35 fields 267.)
const MAX_OBJECTS: usize = 400;

/// What a constructor's cell is: its index, and its layout as one number (0 for a tagged scalar).
type Kind = (u32, u64);

/// What a closure's cell is.
const CLOSURE: Kind = (245, 0);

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
    /// If it is an object: it has one reference, the function's, and the fields `masked` are lent. (What a function is
    /// given, or a call returns, held once may be a tagged scalar that no `case` has told apart from one yet.)
    opened: bool,
    masked: Vec<u32>,
    tag: Option<Kind>,
    slots: Vec<(u32, Val)>,
    /// The function has promised to leave it untouched, or it lies in the function's own frame.
    untouched: bool,
    /// Its place in that frame, if it is there.
    place: Option<u32>,
    /// It has been asked whether it is shared, so it is an object, no tagged scalar.
    asked: bool,
    /// A number in a cell of its own, of this layout ([`cell_of`]): it was made as one, or read as one.
    boxed: Option<u64>,
    /// If it is an object, it has one reference, the function's, also while it isn't opened: then it may lend what was read of
    /// it.
    once: bool,
}

impl Obj {
    fn base(&self) -> bool {
        self.own > 0 || self.persistent || self.outer || self.immediate
    }

    /// Whether it is an object in the function's own frame (`Own.inFrame`).
    fn in_frame(&self) -> bool {
        self.place.is_some()
    }

    fn slot(&self, i: u32) -> Option<Val> {
        self.slots.iter().find(|s| s.0 == i).map(|s| s.1)
    }

    /// Whether its field `i` is known to be what `vs` has there (`Own.sameField`).
    fn has(&self, i: u32, vs: &[Val]) -> bool {
        match (self.slot(i), vs.get(i as usize)) {
            (Some(Val::Ref(r)), Some(Val::Ref(s))) => r == *s,
            (Some(Val::Imm(Some(n))), Some(Val::Imm(Some(k)))) => n == *k,
            _ => false,
        }
    }

    /// Whether it is certain that it is an object, no tagged scalar (`Own.isObject`): its tag is known, or a field, or that it
    /// is a number's cell, or it was asked whether it is shared.
    fn is_object(&self) -> bool {
        let known = self.asked || self.boxed.is_some() || self.tag.is_some();
        !self.immediate && (known || !self.slots.is_empty())
    }
}

/// The objects of a state. States that come of one another share those that are the same in both: at a `case` and at a jump a state is
/// copied, and little of it changes afterwards.
#[derive(Clone, PartialEq, Eq, Default, Debug)]
struct Objs(Vec<Rc<Obj>>);

impl Objs {
    fn len(&self) -> usize {
        self.0.len()
    }

    fn iter(&self) -> impl Iterator<Item = &Obj> + use<'_> {
        self.0.iter().map(|o| &**o)
    }

    fn push(&mut self, o: Obj) {
        self.0.push(Rc::new(o));
    }
}

impl std::ops::Index<usize> for Objs {
    type Output = Obj;
    fn index(&self, s: usize) -> &Obj {
        &self.0[s]
    }
}

impl std::ops::IndexMut<usize> for Objs {
    fn index_mut(&mut self, s: usize) -> &mut Obj {
        Rc::make_mut(&mut self.0[s])
    }
}

impl From<Vec<Obj>> for Objs {
    fn from(objs: Vec<Obj>) -> Objs {
        Objs(objs.into_iter().map(Rc::new).collect())
    }
}

/// A state on the way through a function (`Own.St`).
#[derive(Clone, Default)]
struct St {
    env: FxMap<VarId, Val>,
    /// The variables bound to a [`Val::Flag`], those since forgotten included.
    flags: Vec<VarId>,
    objs: Objs,
    /// An opened object may be some other's lender: what [`St::tidy`] looks for.
    untidy: bool,
}

/// A state a join point is entered in: a certificate is a list of them.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Entry {
    env: Vec<(VarId, Val)>,
    objs: Objs,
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

    /// Nothing is said of what is held once while it isn't opened: where nobody asks, that would only tell states apart.
    fn forget_once(&mut self) {
        for s in 0..self.objs.len() {
            if self.objs[s].once {
                self.objs[s].once = false;
            }
        }
    }
}

/// What makes a function's ownership hold: the states of its join points.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Certificate(Vec<(JoinPointId, Entry)>);

/// What a C function that slean knows does with the array that it is given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OnArray {
    /// It takes this argument and returns it changed, asking first whether anything else holds it. Where nothing does, a second form of
    /// it may run, which does not ask and which returns it held once ([`Sig::second`], `Own.Second`).
    Changes(usize),
    /// It only borrows this one, and leaves it untouched ([`Sig::reading`]).
    Reads(usize),
}

/// What a function declares.
#[derive(Clone)]
pub struct Sig {
    pub params: Vec<Param>,
    /// Of each parameter, whether it leaves the object untouched (`Own.Param.untouched`): it never counts it,
    /// never asks whether it is shared, never puts it anywhere or returns it, and gives it only to
    /// parameters that promise the same. None listed: no promise.
    pub untouched: Vec<bool>,
    /// Compiled from C, where a constant is a call and gives what C makes.
    pub c: bool,
    /// The type of what it returns.
    pub ret: IrType,
    /// Of each parameter, whether it takes the object held once (`Own.Param.held`): the caller gives it the only
    /// reference. None listed: no promise.
    pub held: Vec<bool>,
    /// It returns an object held once (`Own.Sig.held`), the caller's only reference.
    pub held_ret: bool,
    /// A read of an array's element that does not count it, of all four of its arguments.
    pub element: Option<Element>,
    pub on_array: Option<OnArray>,
    /// The C function that a call of it is, if slean knows that one and it's declared with that one's types.
    pub c_fn: Option<CFn>,
    /// A constant whose object is counted like any other: one of the interpreter's, which code compiled just in
    /// time reads. The interpreter holds it for as long as the function runs.
    pub counted: bool,
}

/// The constructors that a function makes in its stack frame, by the variables that they're bound to, and the place that each has there.
pub type InFrame = FxMap<VarId, u32>;

/// What a function, itself or one it calls, declares, if it is known.
pub type Sigs<'a> = dyn Fn(&Name) -> Option<Rc<Sig>> + 'a;

/// What the signature `d` says. Some functions of C's that slean knows give what they return held once; nothing else is promised.
pub fn sig(d: &Signature) -> Sig {
    let known = d.c_fn();
    let counts = known.map(CFn::counts);
    let element = match counts {
        Some(Counts::Lends(element)) => Some(element),
        _ => None,
    };
    // (of the user's own declaration of such a function only where it says what `lean.h` does)
    let right = || known.is_some_and(|f| c_types::refused(&f.symbol(), d).is_none());
    let object = |n: usize, borrow: bool| {
        let objects = d.params().iter().enumerate().filter(|(_, p)| is_obj(&p.ty));
        let at = objects.map(|(k, _)| k).nth(n);
        at.filter(|k| d.params()[*k].borrow == borrow && right())
    };
    let (on_array, held_ret) = match counts {
        Some(Counts::Changes { always }) => {
            let array = object(0, false);
            (array.map(OnArray::Changes), always && array.is_some())
        }
        Some(Counts::Makes) => (None, right()),
        _ => {
            let array = known.and_then(CFn::reads).and_then(|n| object(n, true));
            (array.map(OnArray::Reads), false)
        }
    };
    Sig {
        params: d.params().to_vec(),
        untouched: Vec::new(),
        c: d.ext()
            .is_some_and(|e| crate::jit::c_extern_entry(e).is_some()),
        ret: d.result_type().clone(),
        held: Vec::new(),
        held_ret,
        element,
        on_array,
        c_fn: known.filter(|_| right()),
        counted: false,
    }
}

impl Sig {
    /// The argument that it changes, if it has a second form ([`OnArray::Changes`]).
    fn changes(&self) -> Option<usize> {
        match self.on_array {
            Some(OnArray::Changes(k)) => Some(k),
            _ => None,
        }
    }

    /// What its second form declares, which it has: it takes its array held once, and returns it so.
    pub fn second(&self) -> Option<Sig> {
        let k = self.changes()?;
        Some(Sig {
            held: (0..self.params.len()).map(|i| i == k).collect(),
            held_ret: true,
            ..self.clone()
        })
    }

    /// The same, where it is said of a C function that only reads an array that it leaves it untouched. ([`same_code`] would say less
    /// of a call with such a promise: only those who look for what is held once are told.)
    pub fn reading(mut self) -> Sig {
        if let Some(OnArray::Reads(k)) = self.on_array {
            self.untouched = (0..self.params.len()).map(|i| i == k).collect();
        }
        self
    }
}

fn is_obj(t: &IrType) -> bool {
    matches!(t, IrType::Object | IrType::TObject)
}

/// Whether a number of type `t` is boxed into a tagged scalar, and has no cell.
fn small(t: &IrType) -> bool {
    matches!(t, IrType::UInt8 | IrType::UInt16 | IrType::UInt32)
}

/// The layout, as [`kind`] has it, of the cell that a larger number of type `t` has to itself.
fn cell_of(t: &IrType) -> u64 {
    match t {
        IrType::USize => (1 << 16) + 1,
        IrType::Float32 => 4 + 1,
        _ => 8 + 1,
    }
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

    /// `x` holds nothing any more, and nothing may name it.
    fn unbind(&mut self, x: VarId) {
        self.env.remove(&x);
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
            for s in 0..self.objs.len() {
                if self.objs[s].lenders.iter().any(|&l| opened[l]) {
                    self.objs[s].lenders.retain(|&l| !opened[l]);
                }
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
                    if q.opened || q.own == 0 || q.untouched {
                        return Err(format!(
                            "field {i} of an object was given away, and it is used whole"
                        ));
                    }
                    (q.own, q.once) = (q.own - 1, false);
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
            (self.objs[s].opened, self.objs[s].once) = (false, true);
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
                    (q.own, q.once) = (q.own + 1, false);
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
                if o.own == 0 || o.untouched {
                    return Err("given away, and it is only borrowed".into());
                }
                (o.own, o.once) = (o.own - 1, false);
            }
        }
        Ok(())
    }

    /// What a call returns: a new object, or a number.
    fn result(&mut self, obj: bool, o: Obj) -> Val {
        if obj { self.push(o) } else { Val::Imm(None) }
    }

    /// Whether it is a number or a persistent object (`Own.fixed`).
    fn fixed(&self, w: Val) -> bool {
        !matches!(w, Val::Ref(t) if !(self.objs[t].immediate || self.objs[t].persistent))
    }

    /// Whether the object `w` may be counted once more (`Own.countable`).
    fn countable(&self, w: Val) -> bool {
        match w {
            Val::Ref(t) => !self.objs[t].opened && !self.objs[t].untouched && self.alive(t),
            _ => true,
        }
    }

    /// Whether `w` may go where something held once is asked for (`Own.heldOnce`): a tagged scalar, or an object whose
    /// one reference the function holds.
    fn held_once(&self, w: &Val) -> bool {
        match *w {
            Val::Imm(_) => true,
            Val::Ref(s) => self.objs[s].opened || self.objs[s].once || self.objs[s].immediate,
            _ => false,
        }
    }

    /// What `w` holds may be counted by somebody else from here on (`Own.shareV`).
    fn share(&mut self, w: Val) {
        if let Val::Ref(s) = w
            && self.objs[s].once
        {
            self.objs[s].once = false;
        }
    }

    /// Whether the function has promised to leave the object `w` untouched.
    fn promised(&self, w: Val) -> bool {
        matches!(w, Val::Ref(s) if self.objs[s].untouched && !self.objs[s].immediate)
    }

    /// A call, and after it the objects held once before that it left untouched, opened again: they are held once
    /// still (`Own.reopen`).
    fn call(&mut self, sig: &Sig, ys: &[Arg]) -> Res<()> {
        for s in self.give(sig, ys)? {
            self.open(s);
        }
        Ok(())
    }

    /// What a call is given (`Own.call`), and the objects held once before that it leaves untouched (`Own.heldStill`).
    fn give(&mut self, sig: &Sig, ys: &[Arg]) -> Res<Vec<usize>> {
        let vs = self.args(ys)?;
        if sig.params.len() != ys.len() {
            return Err("called with another number of arguments".into());
        }
        let given = |borrow: bool| {
            let of = sig.params.iter().zip(&vs);
            of.filter(move |(p, _)| is_obj(&p.ty) && p.borrow == borrow)
                .map(|(_, w)| *w)
        };
        let promise = |k: usize| sig.untouched.get(k).is_some_and(|u| *u);
        let lent = |untouched: bool| {
            let of = sig.params.iter().zip(&vs).enumerate();
            of.filter(move |(k, (p, _))| is_obj(&p.ty) && p.borrow && promise(*k) == untouched)
                .map(|(_, (_, w))| *w)
        };
        if lent(false).any(|w| self.promised(w)) {
            return Err(
                "what is to be left untouched is given to one that does not promise it".into(),
            );
        }
        let held = |k: usize| sig.held.get(k).is_some_and(|h| *h);
        let mut held_args = sig.params.iter().zip(&vs).enumerate();
        if held_args.any(|(k, (p, w))| is_obj(&p.ty) && !p.borrow && held(k) && !self.held_once(w))
        {
            return Err("what is given to be held once may be held by something else".into());
        }
        let mut once: Vec<usize> = Vec::new();
        for w in lent(true) {
            if let Val::Ref(s) = w
                && self.objs[s].opened
            {
                once.retain(|t| *t != s);
                once.push(s);
            }
        }
        self.no_flags();
        for w in given(true) {
            self.close_v(w)?;
        }
        for w in given(false) {
            self.consume(w)?;
        }
        self.tidy();
        // (what the callee may count isn't known to be held once after it)
        lent(false).for_each(|w| self.share(w));
        if !given(true).all(|w| self.alive_v(w)) {
            return Err("an argument is borrowed after it may have been freed".into());
        }
        once.retain(|&s| {
            let without = |w| match w {
                Val::Ref(t) => self.alive_but(t, Some(s)),
                _ => true,
            };
            !self.objs[s].opened && self.objs[s].own > 0 && lent(false).all(without)
        });
        let given = |(s, o): (usize, &Obj)| o.in_frame() && !o.opened && !once.contains(&s);
        if self.objs.iter().enumerate().any(given) {
            return Err(
                "an object of the frame is given with something of its own to one that may keep that"
                    .into(),
            );
        }
        Ok(once)
    }

    /// Whether the object that `x` holds has all its parts, and each of them too: what it held when it was made or read, or what was put there since.
    fn has_all_its_parts(&self, x: VarId) -> Res<()> {
        let Val::Ref(s) = self.var(x)? else {
            return Ok(());
        };
        let (mut seen, mut todo) = (vec![false; self.objs.len()], vec![s]);
        while let Some(s) = todo.pop() {
            // (what isn't opened is as others have it)
            if std::mem::replace(&mut seen[s], true) || !self.objs[s].opened {
                continue;
            }
            for i in &self.objs[s].masked {
                match self.objs[s].slot(*i) {
                    Some(Val::Ref(r)) if self.alive(r) => todo.push(r),
                    Some(Val::Imm(_)) => {}
                    _ => return Err(format!("x_{x} may have lost its field {i}")),
                }
            }
        }
        Ok(())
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

/// A function to be checked.
struct Checker<'a> {
    params: &'a [Param],
    /// What it returns.
    ret: &'a IrType,
    body: &'a FnBody,
    /// The constructors that are made in its stack frame.
    frame: &'a InFrame,
    blocks: Vec<Block<'a>>,
    at: FxMap<JoinPointId, usize>,
    types: Types<'a>,
    sigs: &'a Sigs<'a>,
    known: std::cell::RefCell<FxMap<Name, Option<Rc<Sig>>>>,
    /// It promises to return its result held once (`Own.Ctx.held`).
    held_ret: bool,
    /// What each `reuse` can leave in the cell as it is, on every way there: [`leaving`] asks.
    left: std::cell::RefCell<FxMap<VarId, Left>>,
    second: Second<'a>,
    /// Whose reads of fields somebody may look into the object at ([`whole`]).
    looked_into: Option<&'a Reads>,
    /// [`Checker::asks_for_once`].
    asks: std::cell::OnceCell<bool>,
    /// The places at which fields are taken out, or slots emptied: behind one, nothing is said of what's in them ([`taken`]).
    placed: Option<&'a Placed>,
}

/// Which calls go to the second form of what they call, by the variables that they are bound to.
enum Second<'a> {
    /// These.
    Are(&'a FxSet<VarId>),
    /// Those that are given their array held once on every way there: [`once`] looks for them.
    Sought(std::cell::RefCell<Sought>),
}

/// What is known so far of the calls that could go to a second form.
#[derive(Default)]
struct Sought {
    /// Of each, whether it was given its array held once wherever the walk came to it.
    at: FxMap<VarId, bool>,
    /// One was taken for such a call before it was found to be none.
    again: bool,
}

impl<'a> Checker<'a> {
    fn new(d: &'a Decl, frame: &'a InFrame, sigs: &'a Sigs<'a>, second: Second<'a>) -> Res<Self> {
        let Decl::Fdecl {
            params, body, ty, ..
        } = d
        else {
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
        Ok(Checker {
            params,
            ret: ty,
            body,
            frame,
            blocks: bs,
            at,
            types: Types::of(params, body)?,
            sigs,
            known: Default::default(),
            held_ret: sigs(d.name()).is_some_and(|s| s.held_ret),
            left: Default::default(),
            second,
            looked_into: None,
            asks: Default::default(),
            placed: None,
        })
    }

    /// Whether the call that `x` is bound to, with the arguments `ys`, goes to the second form of the function declared as `sig`.
    fn goes_second(&self, p: &St, x: VarId, sig: &Sig, ys: &[Arg]) -> bool {
        let sought = match &self.second {
            Second::Are(xs) => return xs.contains(&x),
            Second::Sought(sought) => &mut *sought.borrow_mut(),
        };
        let Some(array) = sig.changes().and_then(|k| ys.get(k)) else {
            return false;
        };
        let now = p.arg(array).is_ok_and(|w| p.held_once(&w));
        let is = sought.at.entry(x).or_insert(now);
        if *is && !now {
            *is = false;
            // (what it gives was said to be held once, which the first form may not promise)
            sought.again |= !sig.held_ret;
        }
        *is
    }

    /// Whether anything goes by which objects are held once while they aren't opened: a second form is called, or a function that takes
    /// something held once, or this one promises to return what it returns so.
    fn asks_for_once(&self) -> bool {
        let takes = || {
            let mut called = Vec::new();
            self.body.callees(&mut called);
            let takes = |f: &Name| self.sig(f).is_ok_and(|s| s.held.contains(&true));
            called.iter().any(takes)
        };
        *self.asks.get_or_init(|| {
            let second = match self.second {
                Second::Are(xs) => !xs.is_empty(),
                Second::Sought(_) => true,
            };
            second || self.held_ret || takes()
        })
    }

    /// Notes that the `reuse` that `x` is bound to can leave `can` in the cell as it is, on one way there.
    fn can_leave(&self, x: VarId, can: Left) {
        match self.left.borrow_mut().entry(x) {
            std::collections::hash_map::Entry::Vacant(e) => drop(e.insert(can)),
            std::collections::hash_map::Entry::Occupied(mut e) => {
                let left = e.get_mut();
                left.cell &= can.cell;
                left.tag &= can.tag;
                left.fields.retain(|i| can.fields.contains(i));
            }
        }
    }

    fn sig(&self, f: &Name) -> Res<Rc<Sig>> {
        self.known
            .borrow_mut()
            .entry(f.clone())
            .or_insert_with(|| (self.sigs)(f))
            .clone()
            .ok_or_else(|| format!("no signature of {f}"))
    }

    fn block(&self, j: JoinPointId) -> Res<&Block<'a>> {
        let b = self.at.get(&j).ok_or_else(|| format!("no block {j}"))?;
        Ok(&self.blocks[*b])
    }

    /// What `let x : ty := e` does, and what `x` then holds.
    fn expr(&self, p: &mut St, x: VarId, ty: &IrType, e: &Expr) -> Res<Val> {
        let obj = is_obj(ty);
        Ok(match e {
            Expr::Ctor(c, _) if !c.is_ref() => Val::Imm(Some(u64::from(c.cidx))),
            // Nothing counts it, it is gone when the function returns, and its place holds one at a time.
            Expr::Ctor(c, ys) if let Some(&place) = self.frame.get(&x) => {
                let vs = p.args(ys)?;
                if p.objs.iter().any(|o| o.place == Some(place)) {
                    return Err(format!(
                        "place {place} of the frame is taken while the last one is still there"
                    ));
                }
                p.push(Obj {
                    untouched: true,
                    place: Some(place),
                    ..new_object(kind(c), &vs)
                })
            }
            Expr::Ctor(c, ys) => {
                let vs = p.args(ys)?;
                p.push(new_object(kind(c), &vs))
            }
            Expr::Reuse(y, c, left, ys) => {
                let vs = p.args(ys)?;
                let new = new_object(kind(c), &vs);
                // What could be left in the cell as it is: anything, where there is none.
                let all = 0..ys.len() as u32;
                let mut can = Left {
                    cell: false,
                    tag: true,
                    fields: all.clone().collect(),
                };
                if let Val::Ref(s) = p.var(*y)?
                    && !p.objs[s].immediate
                {
                    let o = &p.objs[s];
                    if !o.opened {
                        return Err(format!(
                            "the cell of x_{y} is written, and something else may hold it"
                        ));
                    }
                    if o.untouched {
                        return Err(format!(
                            "the cell of x_{y} is in the frame, and would be written for an object that is not"
                        ));
                    }
                    if o.tag.is_none_or(|k| k.1 != kind(c).1) {
                        return Err(format!("the cell of x_{y} may be of another size"));
                    }
                    can = Left {
                        cell: true,
                        tag: o.tag == Some(kind(c)),
                        fields: all.filter(|&i| o.has(i, &vs)).collect(),
                    };
                    if left.tag && !can.tag {
                        return Err(format!(
                            "the tag of x_{y} is left as it is, and it is another one"
                        ));
                    }
                    if !left.fields.iter().all(|i| can.fields.contains(i)) {
                        return Err(format!(
                            "a field of x_{y} is left as it is, and may be another one"
                        ));
                    }
                    p.no_flags();
                    p.tidy();
                    p.objs[s] = Obj::default();
                }
                if left.cell && !can.cell {
                    return Err(format!(
                        "nothing asks whether x_{y} is a cell, and it is none"
                    ));
                }
                self.can_leave(x, can);
                p.push(new)
            }
            Expr::Reset(..) => return Err("reset".into()),
            Expr::Proj(i, y) => {
                if self.looked_into.is_some_and(|r| r.looked_into(x)) {
                    p.has_all_its_parts(*y)?;
                }
                self.proj(p, *i, *y, obj)?
            }
            Expr::UProj(_, y) | Expr::SProj(_, _, y) | Expr::Unbox(y) => {
                if let Expr::SProj(..) = e
                    && self.looked_into.is_some_and(|r| r.looked_into(x))
                {
                    p.has_all_its_parts(*y)?;
                }
                let w = p.var(*y)?;
                if !p.alive_v(w) {
                    return Err(format!("x_{y} is read after it may have been freed"));
                }
                if let (Expr::Unbox(_), Val::Ref(s)) = (e, w)
                    && !small(ty)
                    && !p.objs[s].immediate
                {
                    p.objs[s].boxed = Some(cell_of(ty));
                }
                Val::Imm(None)
            }
            Expr::Fap(f, ys) if ys.is_empty() => {
                let sig = self.sig(f);
                if sig.as_ref().is_ok_and(|s| s.c) {
                    return Err(format!("no signature of {f}"));
                }
                let counted = sig.is_ok_and(|s| s.counted);
                let o = Obj {
                    persistent: !counted,
                    outer: counted,
                    ..Obj::default()
                };
                p.result(obj, o)
            }
            Expr::Fap(f, ys) => {
                if let Some((d, x)) = self.element_of(f, ys) {
                    return self.element(p, d, x, obj);
                }
                let sig = self.sig(f)?;
                if sig.element.is_some() {
                    return Err(format!(
                        "{f} is given something else than an array's element"
                    ));
                }
                let sig = match self.goes_second(p, x, &sig, ys) {
                    true => Rc::new(
                        sig.second()
                            .ok_or_else(|| format!("no second form of {f}"))?,
                    ),
                    false => sig,
                };
                p.call(&sig, ys)?;
                let own = Obj {
                    own: 1,
                    once: sig.held_ret,
                    ..Obj::default()
                };
                p.result(obj, own)
            }
            // Whoever applies a closure gives it anything.
            Expr::Pap(f, _) if self.sig(f)?.held.contains(&true) => {
                return Err(format!(
                    "a closure is made of {f}, which takes something held once"
                ));
            }
            // One that holds nothing may be made once, and never counted.
            Expr::Pap(_, ys) if ys.is_empty() => p.push(Obj {
                own: 1,
                ..Obj::default()
            }),
            Expr::Pap(_, ys) => {
                let vs = p.args(ys)?;
                p.push(new_object(CLOSURE, &vs))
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
            Expr::Box(t, _) if small(t) => Val::Imm(None),
            Expr::Lit(LitVal::Num(n), _) if !obj || n.to_u64().is_some_and(|n| n < 1 << 63) => {
                Val::Imm(n.to_u64())
            }
            Expr::Box(t, _) => p.push(Obj {
                own: 1,
                boxed: Some(cell_of(t)),
                ..Obj::default()
            }),
            Expr::Lit(..) => p.push(Obj {
                own: 1,
                ..Obj::default()
            }),
            Expr::IsShared(x) => match p.var(*x)? {
                Val::Ref(s) if p.objs[s].immediate => {
                    return Err("a tagged scalar is asked whether it is shared".into());
                }
                Val::Ref(s) if p.objs[s].untouched => {
                    return Err(format!(
                        "x_{x} is asked whether it is shared, and it is to be left untouched"
                    ));
                }
                Val::Ref(s) if !p.alive(s) => {
                    return Err(format!("x_{x} is read after it may have been freed"));
                }
                Val::Ref(s) => {
                    p.objs[s].asked = true;
                    match p.objs[s].opened {
                        true => Val::Imm(Some(0)),
                        false => Val::Flag(s),
                    }
                }
                _ => {
                    return Err(format!(
                        "x_{x}, not an object, is asked whether it is shared"
                    ));
                }
            },
        })
    }

    /// What `f` reads without counting it: an element of an array, or what stands for one that is not there.
    fn element_of(&self, f: &Name, ys: &[Arg]) -> Option<(Arg, VarId)> {
        let e = self.sig(f).ok()?.element?;
        match ys[..] {
            [_, _, _, _] => match (e.default, ys[e.array]) {
                (Some(d), Arg::Var(x)) => Some((ys[d], x)),
                (None, Arg::Var(x)) => Some((Arg::Erased, x)),
                _ => None,
            },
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

    fn element(&self, p: &mut St, d: Arg, x: VarId, obj: bool) -> Res<Val> {
        let d = p.arg(&d)?;
        let w = p.var(x)?;
        let Val::Ref(s) = w else {
            return Err(format!("an element of x_{x}, not an object, is read"));
        };
        if p.objs[s].in_frame() {
            return Err(format!("an element of x_{x}, which is no array, is read"));
        }
        // What stands for an element that is not there is counted, for nobody, so it is never freed.
        let never = p.fixed(d);
        if !never {
            p.no_flags();
        }
        p.close_v(d)?;
        p.close_v(w)?;
        p.tidy();
        if !never {
            p.share(d);
        }
        if !p.alive(s) {
            return Err(format!(
                "an element of x_{x} is read after it may have been freed"
            ));
        }
        if !never && !p.countable(d) {
            return Err(format!(
                "what stands for an element that x_{x} has not is counted, and may not be"
            ));
        }
        let o = &p.objs[s];
        let element = if o.persistent && never {
            Obj {
                persistent: true,
                ..Obj::default()
            }
        } else if o.persistent || o.outer {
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
                let w = self.expr(p, *x, ty, e)?;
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
                (o.tag, o.boxed) = (o.tag.map(|t| (*k, t.1)), None);
            }
            Instr::USet(x, _, _) | Instr::SSet(x, ..) => {
                p.own1(*x)?;
            }
            Instr::Inc { x, n, .. } => {
                let w = p.var(*x)?;
                if let Val::Ref(s) = w
                    && !(p.objs[s].immediate || p.objs[s].persistent)
                {
                    if p.objs[s].untouched {
                        return Err(format!("x_{x} is counted, and it is to be left untouched"));
                    }
                    p.no_flags();
                    p.close_v(w)?;
                    p.tidy();
                    if !p.alive(s) {
                        return Err(format!("x_{x} is counted after it may have been freed"));
                    }
                    p.objs[s].own += u64::from(*n);
                    p.objs[s].once = false;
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
                    None if o.opened && o.is_object() => None,
                    None => {
                        o.immediate = true;
                        o.own = 0;
                        (o.opened, o.once) = (false, false);
                        o.masked.clear();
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
            self.fits(&p, i)?;
            self.step(&mut p, i)?;
        }
        match &b.term {
            Terminal::Unreachable => Ok(()),
            Terminal::Ret(a) => {
                let w = p.arg(a)?;
                if self.held_ret && !p.held_once(&w) {
                    return Err("what is returned held once may be held by something else".into());
                }
                p.no_flags();
                p.consume(w)?;
                if p.objs.iter().any(Obj::in_frame) {
                    return Err("an object of the frame is left when the function returns".into());
                }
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
            Terminal::Case { x, x_ty, alts, .. } => {
                self.fits_case(&p, *x, x_ty)?;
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
                let mut entered = false;
                for a in alts {
                    if let Some(q) = self.enter(p.clone(), *x, w, &names, a)? {
                        entered = true;
                        self.walk(q, alt_body(a), jump)?;
                    }
                }
                // (compiled, the last is taken for what no other is)
                match entered {
                    true => Ok(()),
                    false => Err(format!("a case has nothing for what x_{x} is")),
                }
            }
        }
    }

    /// The free variables of each block, those of the blocks it jumps to included; `numbers`: also those that [`Checker::uses`]
    /// leaves out.
    fn frees(&self, numbers: bool) -> Vec<Vec<VarId>> {
        let mut order = Vec::with_capacity(self.blocks.len());
        self.inner_first(self.body, &mut order);
        let mut m: Vec<Option<Vec<VarId>>> = vec![None; self.blocks.len()];
        // (one round, but where a loop jumps to a block that isn't done yet)
        loop {
            let mut again = false;
            for &k in &order {
                let b = &self.blocks[k];
                let mut bound = b.params.iter().map(|p| p.x).collect();
                let mut acc = BTreeSet::new();
                again |= self.free_in(&m, b.body, &mut bound, numbers, &mut acc);
                let now = Some(acc.into_iter().collect());
                let before = std::mem::replace(&mut m[k], now);
                again |= before.is_some() && before != m[k];
            }
            if !again {
                return m.into_iter().map(Option::unwrap_or_default).collect();
            }
        }
    }

    /// The blocks of `b`, each behind those that stand before it or in it: where it jumps to, if that's no loop.
    fn inner_first(&self, b: &FnBody, out: &mut Vec<usize>) {
        for i in &b.instrs {
            if let Instr::Jdecl(j, _, body) = i {
                self.inner_first(body, out);
                out.extend(self.at.get(j));
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                self.inner_first(alt_body(a), out);
            }
        }
    }

    /// The variables of `b` that aren't `bound`; `m`: those of the blocks, as far as they're known. Gives whether it jumps to one that isn't.
    fn free_in(
        &self,
        m: &[Option<Vec<VarId>>],
        b: &FnBody,
        bound: &mut FxSet<VarId>,
        numbers: bool,
        acc: &mut BTreeSet<VarId>,
    ) -> bool {
        let (mut new, mut unknown) = (Vec::new(), false);
        for i in &b.instrs {
            if let Instr::Jdecl(..) = i {
                continue;
            }
            let mut use_ = |x: VarId| {
                if !bound.contains(&x) {
                    acc.insert(x);
                }
            };
            self.uses(i, &mut use_);
            if numbers {
                Self::written(i, &mut use_);
            }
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
                    unknown |= self.free_in(m, alt_body(a), bound, numbers, acc);
                }
            }
            Terminal::Ret(a) => arg_var(a).into_iter().for_each(add),
            Terminal::Jmp(j, ys) => {
                ys.iter().filter_map(arg_var).for_each(&mut add);
                if let Some(b) = self.at.get(j) {
                    unknown = m[*b].is_none();
                    m[*b].iter().flatten().copied().for_each(add);
                }
            }
            Terminal::Unreachable => {}
        }
        for x in new {
            bound.remove(&x);
        }
        unknown
    }

    /// The variables that [`Checker::uses`] leaves out, and an array's index.
    fn written(i: &Instr, f: &mut dyn FnMut(VarId)) {
        match i {
            Instr::Vdecl(_, _, Expr::Box(_, y))
            | Instr::USet(_, _, y)
            | Instr::SSet(_, _, _, y, _) => f(*y),
            Instr::Vdecl(_, _, Expr::Fap(_, ys)) => ys.iter().filter_map(arg_var).for_each(f),
            _ => {}
        }
    }

    /// The variables `i` reads or changes, numbers written into a cell or a box left out: no
    /// object is among them.
    fn uses(&self, i: &Instr, f: &mut dyn FnMut(VarId)) {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Fap(g, ys) if let Some((d, x)) = self.element_of(g, ys) => {
                    [d, Arg::Var(x)].iter().filter_map(arg_var).for_each(f);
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
    if p.objs[s].lenders.contains(&l) {
        return true;
    }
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
        && (!(v.opened || o.in_frame()) || v.own > 0)
        && v.masked == o.masked
        && (v.tag.is_none() || v.tag == o.tag)
        && (!o.immediate || v.immediate || v.tag.is_none())
        && v.slots
            .iter()
            .all(|&(i, w)| o.slot(i).is_some_and(|u| val_le(p, m, u, w)))
        && v.lenders
            .iter()
            .all(|&l| m.get(l).is_some_and(|&l| lends_to(p, l, s)))
        && (v.untouched, v.place) == (o.untouched, o.place)
        // (one that is there and has a constructor or a field is an object, asked or not)
        && (!v.asked || o.asked || o.base() && o.is_object())
        && (v.boxed.is_none() || v.boxed == o.boxed)
        && (!v.once || o.once && v.own > 0)
}

/// Whether state `p` is one that `q` tells of, whose object `t` is `p`'s object `m[t]`. `now`: see [`value`].
fn entails(p: &St, q: &Entry, now: &[(VarId, Val)], m: &[usize]) -> bool {
    let mut seen = vec![false; p.objs.len()];
    m.len() == q.objs.len()
        && (m.iter()).all(|&s| s < seen.len() && !std::mem::replace(&mut seen[s], true))
        && (q.env.iter().enumerate())
            .all(|(k, (x, v))| value(p, now, k, *x).is_some_and(|w| val_le(p, m, w, *v)))
        // an opened object is not forgotten: nothing could put its fields back; nor is one in the frame
        && (0..p.objs.len())
            .all(|s| !(p.objs[s].opened || p.objs[s].in_frame()) || seen[s])
        && (0..q.objs.len()).all(|t| obj_le(p, m, m[t], &q.objs[t]))
}

/// What keeps an object with the lenders `ls` alive, the nearest first.
fn lenders_of(p: &St, ls: &[usize]) -> Vec<usize> {
    let (mut out, mut ls) = (Vec::new(), ls.to_vec());
    for _ in 0..20 {
        let mut next: Vec<usize> = Vec::new();
        for l in ls.iter().flat_map(|&l| &p.objs[l].lenders) {
            if !next.contains(l) {
                next.push(*l);
            }
        }
        out.append(&mut ls);
        ls = next;
    }
    out
}

/// Whether the first state's object `o` may be what the second says `v` of, by itself.
fn like(o: &Obj, v: &Obj) -> bool {
    may_be(o, v) && v.opened == o.opened && v.once <= o.once
}

/// The same, whether it's whole or not.
fn may_be(o: &Obj, v: &Obj) -> bool {
    v.own <= o.own
        && (!v.outer || o.outer || o.persistent)
        && (v.untouched, v.place) == (o.untouched, o.place)
}

/// A guess at `m`, checked by [`entails`]: the objects that variables and known fields lead to, those of `more` too,
/// then those that only lend, which the second state may name by another of the chain. `now`: see [`value`].
fn guess(
    p: &St,
    q: &Entry,
    now: &[(VarId, Val)],
    more: impl Iterator<Item = (Val, Val)>,
) -> Vec<usize> {
    let mut m: Vec<Option<usize>> = vec![None; q.objs.len()];
    let mut order: Vec<usize> = Vec::with_capacity(q.objs.len());
    // (what is still to be looked at, the first first: `at` says how far it has come)
    let mut work: Vec<(Val, Val)> = Vec::with_capacity(2 * q.env.len() + q.objs.len());
    for (k, (x, v)) in q.env.iter().enumerate() {
        work.extend(value(p, now, k, *x).map(|w| (w, *v)));
    }
    work.extend(more);
    let mut at = 0;
    for _ in 0..20 * (q.objs.len() + q.env.len()) + 200 {
        at += 1;
        let (s, t) = match work.get(at - 1).copied() {
            Some((Val::Ref(s), Val::Ref(t)) | (Val::Flag(s), Val::Flag(t))) => (s, t),
            Some(_) => continue,
            None => {
                let left = order.iter().find_map(|&t| {
                    q.objs[t].lenders.iter().find_map(|&k| {
                        if m[k].is_some() {
                            return None;
                        }
                        let mut ls = lenders_of(p, &p.objs[m[t]?].lenders).into_iter();
                        let fits =
                            |l: &usize| like(&p.objs[*l], &q.objs[k]) && !m.contains(&Some(*l));
                        Some((ls.find(fits)?, k))
                    })
                });
                match left {
                    Some(pair) => pair,
                    None => break,
                }
            }
        };
        if m[t].is_some() {
            continue;
        }
        m[t] = Some(s);
        order.push(t);
        let slots = q.objs[t].slots.iter();
        work.extend(slots.filter_map(|&(i, w)| Some((p.objs[s].slot(i)?, w))));
    }
    m.into_iter().map(|s| s.unwrap_or(p.objs.len())).collect()
}

/// The state a block is entered in that uses variables which hold `env` in `p`, its objects numbered in order; `once`: whether anything goes by
/// which of them are held once. (Which of them are numbers' cells only the comparison of two codes goes by.)
fn norm(p: &St, env: Vec<(VarId, Val)>, once: bool) -> Entry {
    let mut e = norm_with(p, env, &[]).0;
    for s in 0..e.objs.len() {
        if e.objs[s].boxed.is_some() {
            e.objs[s].boxed = None;
        }
    }
    if !once {
        e.forget_once();
    }
    e
}

/// The same, where the objects `more` are asked for as well, and the number that each object has got.
fn norm_with(p: &St, env: Vec<(VarId, Val)>, more: &[usize]) -> (Entry, Vec<Option<usize>>) {
    // (by object: whether a variable or `more` names it)
    let mut direct = vec![false; p.objs.len()];
    let named = env.iter().filter_map(|(_, w)| match w {
        Val::Ref(s) => Some(*s),
        _ => None,
    });
    named
        .chain(more.iter().copied())
        .for_each(|s| direct[s] = true);
    fn lift(p: &St, direct: &[bool], n: usize, l: usize, out: &mut Vec<usize>) {
        if n == 0 {
            return;
        }
        let o = &p.objs[l];
        if direct[l] || o.base() || o.opened {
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
                .retain(|(_, w)| matches!(w, Val::Ref(t) if direct[*t]));
        }
        o
    };
    // (the number that each object gets, by its number here)
    let mut num: Vec<Option<usize>> = vec![None; p.objs.len()];
    let mut objs = Vec::new();
    let mut work: VecDeque<usize> = env
        .iter()
        .filter_map(|(_, w)| match w {
            Val::Ref(s) | Val::Flag(s) => Some(*s),
            Val::Imm(_) => None,
        })
        .chain(more.iter().copied())
        .collect();
    while let Some(s) = work.pop_front() {
        if num[s].is_some() {
            continue;
        }
        num[s] = Some(objs.len());
        let o = trim(s);
        work.extend(o.slots.iter().filter_map(|(_, w)| match w {
            Val::Ref(t) => Some(*t),
            _ => None,
        }));
        work.extend(&o.lenders);
        objs.push(o);
    }
    let ren = |w: Val| match w {
        Val::Ref(s) => Val::Ref(num[s].unwrap_or(0)),
        Val::Flag(s) => Val::Flag(num[s].unwrap_or(0)),
        w => w,
    };
    for o in &mut objs {
        for l in &mut o.lenders {
            *l = num[*l].expect("a lender is numbered");
        }
        o.lenders.sort_unstable();
        for (_, w) in &mut o.slots {
            *w = ren(*w);
        }
        o.slots.sort_by_key(|k| k.0);
    }
    let env = env.into_iter().map(|(x, w)| (x, ren(w))).collect();
    let objs = objs.into();
    (Entry { env, objs }, num)
}

/// What is known of the object that the parameter `k`, `q`, is given; `untouched`: what its function promises.
fn given(k: usize, q: &Param, untouched: &[bool], held: &[bool]) -> Obj {
    let held = !q.borrow && held.get(k).is_some_and(|h| *h);
    Obj {
        own: u64::from(!q.borrow),
        outer: q.borrow,
        untouched: q.borrow && untouched.get(k).is_some_and(|u| *u),
        // (`Own.start`: what it is given held once, it holds the one reference to)
        opened: held,
        ..Obj::default()
    }
}

/// What is known when a function starts, which promises `untouched` and takes `held` held once.
fn start(params: &[Param], untouched: &[bool], held: &[bool]) -> St {
    let mut p = St::default();
    for (k, q) in params.iter().enumerate() {
        let w = if is_obj(&q.ty) {
            p.push(given(k, q, untouched, held))
        } else {
            Val::Imm(None)
        };
        p.bind(q.x, w);
    }
    p
}

/// The certificate that `d`, with the constructors `frame` in its stack frame, counts its references right and
/// keeps what `sigs` says it promises, or why there is none.
pub fn certify(d: &Decl, frame: &InFrame, sigs: &Sigs) -> Result<Certificate, String> {
    let none = FxSet::default();
    certified(&Checker::new(d, frame, sigs, Second::Are(&none))?, d, sigs)
}

/// spec 043 FR20: whether each object that somebody looks into by `reads`, when a field of it is read in `d`, has all its parts there. (Of a function
/// that [`certify`] says yes to.)
pub(crate) fn whole(d: &Decl, frame: &InFrame, reads: &Reads, sigs: &Sigs) -> Result<(), String> {
    let none = FxSet::default();
    let mut c = Checker::new(d, frame, sigs, Second::Are(&none))?;
    c.looked_into = Some(reads);
    certified(&c, d, sigs).map(drop)
}

/// [`certify`] of `d` where the calls `once`, by the variables that they are bound to, go to the second forms of what they call.
pub fn certify_once(
    d: &Decl,
    frame: &InFrame,
    once: &FxSet<VarId>,
    sigs: &Sigs,
) -> Result<Certificate, String> {
    certified(&Checker::new(d, frame, sigs, Second::Are(once))?, d, sigs)
}

/// The calls of `d`, by the variables that they are bound to, that change an array ([`OnArray::Changes`]).
pub fn changes(d: &Decl, sigs: &Sigs) -> Vec<VarId> {
    fn all(b: &FnBody, changes: &dyn Fn(&Name) -> bool, out: &mut Vec<VarId>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, Expr::Fap(f, _)) if changes(f) => out.push(*x),
                Instr::Jdecl(_, _, b) => all(b, changes, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| all(alt_body(a), changes, out));
        }
    }
    let mut out = Vec::new();
    if let Decl::Fdecl { body, .. } = d {
        let changes = |f: &Name| sigs(f).is_some_and(|s| s.changes().is_some());
        all(body, &changes, &mut out);
    }
    out
}

/// The calls of `d`, by the variables that they are bound to, that change an array which nothing else holds on any way there, so that
/// each may go to the second form of what it calls, which does not ask (spec 048 FR18, `Own.once_ok`). [`certify_once`] decides.
pub fn once(d: &Decl, frame: &InFrame, sigs: &Sigs) -> FxSet<VarId> {
    if changes(d, sigs).is_empty() {
        return FxSet::default();
    }
    let sought = Second::Sought(Default::default());
    let Ok(c) = Checker::new(d, frame, sigs, sought) else {
        return FxSet::default();
    };
    let Second::Sought(sought) = &c.second else {
        unreachable!()
    };
    while certified(&c, d, sigs).is_ok() {
        let mut sought = sought.borrow_mut();
        if !std::mem::take(&mut sought.again) {
            let calls = sought.at.iter().filter(|(_, is)| **is);
            return calls.map(|(x, _)| *x).collect();
        }
        // (once more, from what is known to be none: one call more than the time before)
        sought.at.retain(|_, is| !*is);
    }
    FxSet::default()
}

/// `d`, where each `reuse` that one of `cells` is bound to leaves in the cell what is there already, as far as the check
/// knows it (`Own.Left`): an error unless [`certify`] says yes to `d`.
pub fn leaving(d: &Decl, cells: &FxSet<VarId>, sigs: &Sigs) -> Result<Decl, String> {
    let (frame, none) = (InFrame::default(), FxSet::default());
    let c = Checker::new(d, &frame, sigs, Second::Are(&none))?;
    certified(&c, d, sigs)?;
    let mut left = c.left.take();
    left.retain(|x, _| cells.contains(x));
    let mut d = d.clone();
    if let Decl::Fdecl { body, .. } = &mut d {
        leave(body, &left);
    }
    Ok(d)
}

fn leave(b: &mut FnBody, left: &FxMap<VarId, Left>) {
    for i in &mut b.instrs {
        match i {
            Instr::Vdecl(x, _, Expr::Reuse(_, _, l, _)) => {
                if let Some(left) = left.get(x) {
                    l.clone_from(left);
                }
            }
            Instr::Jdecl(_, _, b) => leave(b, left),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &mut b.term {
        for Alt::Ctor(_, b) | Alt::Default(b) in alts {
            leave(b, left);
        }
    }
}

/// What `d`, which `c` is for, knows when it starts.
fn first(c: &Checker, d: &Decl, sigs: &Sigs) -> St {
    let promises = sigs(d.name());
    let (untouched, held) = promises
        .as_deref()
        .map_or((&[][..], &[][..]), |s| (&s.untouched, &s.held));
    start(c.params, untouched, held)
}

/// What [`certify`] says of `d`, which `c` is for.
fn certified(c: &Checker, d: &Decl, sigs: &Sigs) -> Result<Certificate, String> {
    c.fit()?;
    // Each state is walked once, and what every jump leaves must be one of them: what `Own.certified` asks
    // of a certificate. (Which states these are is not proved, and need not be.)
    // (where a slot is emptied, each variable that's named has to be known for something else than the array: numbers, too)
    let frees = c.frees(c.placed.is_some_and(|places| !places.slots.is_empty()));
    let mut found: Vec<(JoinPointId, Entry)> = Vec::new();
    let mut of: Vec<Vec<usize>> = vec![Vec::new(); c.blocks.len()];
    let mut next = 0;
    let mut now: Vec<(VarId, Val)> = Vec::new();
    let (mut p, mut b) = (first(c, d, sigs), c.body);
    loop {
        c.walk(p, b, &mut |j, p| {
            let k = c.at[&j];
            let used = c.blocks[k].params.iter().map(|p| p.x);
            now.clear();
            now.extend(held(&p, used.chain(frees[k].iter().copied())));
            if of[k].iter().rev().any(|&i| tells_of(&found[i].1, &p, &now)) {
                return Ok(());
            }
            let place = c.placed.and_then(|places| places.behind(j));
            // (its variables hold the same as in `p`)
            let seen = place.as_ref().and_then(|s| s.whole(&p));
            let mut q = norm(seen.as_ref().unwrap_or(&p), now.clone(), c.asks_for_once());
            if let Some(s) = place {
                s.forget(&mut q);
            }
            if q.objs.len() > MAX_OBJECTS {
                return Err("too many objects at a block".into());
            }
            if found.len() == MAX_STATES {
                return Err(TOO_MANY_WAYS.into());
            }
            if !tells_of(&q, &p, &now) {
                return Err(format!("no state tells of a jump to block {j}"));
            }
            of[k].push(found.len());
            found.push((j, q));
            Ok(())
        })?;
        let Some((j, q)) = found.get(next) else {
            return Ok(Certificate(found));
        };
        next += 1;
        (p, b) = (q.state(), c.block(*j)?.body);
    }
}

/// Whether each variable of `d` is bound once, and used as what its type says. [`certify`] asks that too.
pub fn fit(d: &Decl, sigs: &Sigs) -> Result<(), String> {
    let none = FxSet::default();
    Checker::new(d, &InFrame::default(), sigs, Second::Are(&none))?.fit()
}

/// What the variables `xs` hold in `p`, of those that hold something.
fn held(p: &St, xs: impl Iterator<Item = VarId>) -> impl Iterator<Item = (VarId, Val)> {
    xs.filter_map(|x| Some((x, *p.env.get(&x)?)))
}

/// What the `k`th variable of an entry, `x`, holds in `p`. `now`: what the entry's variables hold there, mostly, in the entry's order: then nobody has to look for it.
fn value(p: &St, now: &[(VarId, Val)], k: usize, x: VarId) -> Option<Val> {
    match now.get(k) {
        Some((y, w)) if *y == x => Some(*w),
        _ => p.env.get(&x).copied(),
    }
}

/// Whether `q` tells of the state `p`, as it is or with the objects whole that `q` says are (`Own.tellsOf`). `now`: see [`value`].
fn tells_of(q: &Entry, p: &St, now: &[(VarId, Val)]) -> bool {
    let tells = |p: &St| entails(p, q, now, &guess(p, q, now, std::iter::empty()));
    match may_tell_of(q, p, now) {
        Some(Told::AsItIs) => tells(p),
        Some(Told::Whole) => whole_as(p, q).is_some_and(|p| tells(&p)),
        None => false,
    }
}

/// `p`, where each object is whole again, what its fields hold back in them, that `q` says is (`Own.wholeAs`). The variables hold what they did. `None`: one can't be.
fn whole_as(p: &St, q: &Entry) -> Option<St> {
    let mut p = p.clone();
    for (x, v) in &q.env {
        if let (Some(Val::Ref(s)), Val::Ref(t)) = (p.env.get(x).copied(), v)
            && p.objs[s].opened
            && !q.objs[*t].opened
        {
            p.close_v(Val::Ref(s)).ok()?;
        }
    }
    Some(p)
}

/// How one state may tell of another.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Told {
    AsItIs,
    /// With objects whole of which only the other one has the fields apart ([`whole_as`]).
    Whole,
}

/// What the variables hold tells most states apart: what needs no matching of the objects, and what no object's being whole would change. `now`: see [`value`].
fn may_tell_of(q: &Entry, p: &St, now: &[(VarId, Val)]) -> Option<Told> {
    let mut how = Told::AsItIs;
    for (k, (x, v)) in q.env.iter().enumerate() {
        let is = match (value(p, now, k, *x)?, *v) {
            (Val::Ref(s), Val::Ref(t)) => {
                let (o, v) = (&p.objs[s], &q.objs[t]);
                let whole = o.opened && !v.opened;
                if whole {
                    how = Told::Whole;
                }
                (whole && may_be(o, v) || like(o, v))
                    && v.immediate <= o.immediate
                    && (v.tag.is_none() || v.tag == o.tag)
            }
            (Val::Flag(_), Val::Flag(_)) => true,
            (w, v) => val_le(p, &[], w, v),
        };
        if !is {
            return None;
        }
    }
    Some(how)
}

impl std::fmt::Display for Certificate {
    /// As `Reading.lean` reads it: tokens, and each list behind its length.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0.len())?;
        self.0.iter().try_for_each(|(j, q)| write!(f, " {j}{q}"))
    }
}

impl std::fmt::Display for Entry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let val = |w: &Val| match w {
            Val::Imm(None) => "?".to_string(),
            Val::Imm(Some(n)) => format!("{n}"),
            Val::Ref(s) => format!("r{s}"),
            Val::Flag(s) => format!("f{s}"),
        };
        write!(f, " {}", self.env.len())?;
        for (x, w) in &self.env {
            write!(f, " {x} {}", val(w))?;
        }
        write!(f, " {}", self.objs.len())?;
        for o in self.objs.iter() {
            let of = [
                ('o', o.outer),
                ('p', o.persistent),
                ('i', o.immediate),
                ('u', o.opened),
                ('n', o.untouched),
                ('a', o.asked),
                ('s', o.once),
            ];
            let is: String = of.iter().filter(|(_, b)| *b).map(|(c, _)| *c).collect();
            write!(f, " {} .{is} {}", o.own, o.lenders.len())?;
            o.lenders.iter().try_for_each(|l| write!(f, " {l}"))?;
            write!(f, " {}", o.masked.len())?;
            o.masked.iter().try_for_each(|i| write!(f, " {i}"))?;
            match o.tag {
                Some((k, z)) => write!(f, " 1 {k} {z}")?,
                None => write!(f, " 0")?,
            }
            write!(f, " {}", o.slots.len())?;
            for (i, w) in &o.slots {
                write!(f, " {i} {}", val(w))?;
            }
            match o.place {
                Some(x) => write!(f, " 1 {x}")?,
                None => write!(f, " 0")?,
            }
            match o.boxed {
                Some(l) => write!(f, " 1 {l}")?,
                None => write!(f, " 0")?,
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo};
    use IrType::{Object, TObject, Tagged, UInt8, UInt64};

    /// spec 048 FR4: what stands for an element that an array has not is counted once more, for nobody. So it may be
    /// an object of the function's, which is there still when the function has released it. But nothing goes by
    /// its count any more, and it is none that the function promised to leave untouched, or that is gone.
    #[test]
    fn what_stands_for_an_element_may_be_an_object_of_the_functions() {
        let param = |x, borrow, ty| Param { x, borrow, ty };
        // T.f (x_1 : Object) (x_2 : @& Object) (x_3 : @& Tagged) := …
        let check = |takes: bool, instrs: Vec<Instr>, term: Terminal| {
            let params = vec![
                param(1, !takes, Object),
                param(2, true, Object),
                param(3, true, Tagged),
            ];
            let d = Decl::Fdecl {
                name: Name::from_dotted("T.f"),
                params: params.clone(),
                ty: TObject,
                body: FnBody { instrs, term },
                info: DeclInfo::default(),
            };
            let sigs = |f: &Name| {
                let reads = f.to_string() == "T.get";
                let kind = param(0, true, IrType::Erased);
                let element = reads.then_some(Element {
                    array: 2,
                    default: Some(1),
                });
                Some(Rc::new(Sig {
                    params: match reads {
                        true => [vec![kind], params.clone()].concat(),
                        false => params.clone(),
                    },
                    untouched: vec![!takes && !reads],
                    c: reads,
                    ret: TObject,
                    held: Vec::new(),
                    held_ret: false,
                    element,
                    on_array: None,
                    c_fn: None,
                    counted: false,
                }))
            };
            certify(&d, &InFrame::default(), &sigs).map(drop)
        };
        let var = Arg::Var;
        let get = Expr::Fap(
            Name::from_dotted("T.get"),
            vec![Arg::Erased, var(1), var(2), var(3)],
        );
        let get = || Instr::Vdecl(4, TObject, get.clone());
        let count = |x, up| match up {
            true => Instr::Inc {
                x,
                n: 1,
                check: true,
                persistent: false,
            },
            false => Instr::Dec {
                x,
                n: 1,
                check: true,
                persistent: false,
            },
        };
        let (keep, release) = (|| count(4, true), || count(1, false));
        let ret = |x| Terminal::Ret(var(x));
        assert_eq!(check(true, vec![get(), keep(), release()], ret(4)), Ok(()));
        assert_eq!(check(true, vec![get(), release(), keep()], ret(4)), Ok(()));
        let gone = check(true, vec![release(), get(), keep()], ret(4));
        let promised = check(false, vec![get(), keep()], ret(4));
        for said in [gone, promised] {
            let said = said.unwrap_err();
            assert!(said.contains("is counted, and may not be"), "{said}");
        }
        // asked whether it is shared, and changed where it is not
        let written = |between: Vec<Instr>| {
            let asked = Instr::Vdecl(5, UInt8, Expr::IsShared(1));
            let alt = |cidx, instrs| {
                let name = Name::from_dotted("Bool.k");
                let of = CtorInfo {
                    name,
                    cidx,
                    size: 0,
                    usize: 0,
                    ssize: 0,
                };
                Alt::Ctor(
                    of,
                    FnBody {
                        instrs,
                        term: ret(1),
                    },
                )
            };
            let write = vec![
                Instr::Vdecl(6, TObject, Expr::Proj(0, 1)),
                count(6, false),
                Instr::Set(1, 0, Arg::Erased),
            ];
            let case = Terminal::Case {
                tid: Name::from_dotted("Bool").into(),
                x: 5,
                x_ty: UInt8,
                alts: vec![alt(0, write), alt(1, vec![])],
            };
            check(true, [vec![asked], between].concat(), case)
        };
        assert_eq!(written(vec![]), Ok(()));
        let said = written(vec![get()]).unwrap_err();
        assert!(said.contains("it is only borrowed"), "{said}");
    }

    /// What the check says of `T.f (x_1 : TObject) (x_2 : @& TObject) : TObject := body`, which takes `x_1` held once if
    /// `takes`, and returns its result so if `returns`. It may call `T.takes`, which takes what it is given held once,
    /// `T.gives`, whose result is held once, and `T.may`, which promises nothing.
    fn promising(takes: bool, returns: bool, body: FnBody) -> Result<(), String> {
        let param = |x, borrow| Param {
            x,
            borrow,
            ty: TObject,
        };
        let params = vec![param(1, false), param(2, true)];
        let d = Decl::Fdecl {
            name: Name::from_dotted("T.f"),
            params: params.clone(),
            ty: TObject,
            body,
            info: DeclInfo::default(),
        };
        let sigs = |f: &Name| {
            let f = f.to_string();
            Some(Rc::new(Sig {
                params: match f.as_str() {
                    "T.f" => params.clone(),
                    _ => vec![param(1, false)],
                },
                untouched: Vec::new(),
                c: false,
                ret: TObject,
                held: vec![f == "T.takes" || f == "T.f" && takes],
                held_ret: f == "T.gives" || f == "T.f" && returns,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        certify(&d, &InFrame::default(), &sigs).map(drop)
    }

    /// `T.L.nil`, a number, or `T.L.cons`, an object with two fields.
    fn list(cidx: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted(["T.L.nil", "T.L.cons"][cidx as usize]),
            cidx,
            size: 2 * cidx,
            usize: 0,
            ssize: 0,
        }
    }

    fn count_up(x: VarId) -> Instr {
        Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        }
    }

    fn count_down(x: VarId) -> Instr {
        Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        }
    }

    fn returning(instrs: Vec<Instr>, x: VarId) -> FnBody {
        FnBody {
            instrs,
            term: Terminal::Ret(Arg::Var(x)),
        }
    }

    /// The calls of `T.f (x_1 : Object) (x_2 : @& Object) : Object := body` that go to a second form ([`once`]). The check says yes to
    /// just those, and to none more. It may call these, `a` being an array:
    /// - `A.set a x`, which returns `a` changed, or as it is; `A.fset a x`, which always changes it;
    /// - `A.make`, whose array nobody else holds; `A.size a`, which only reads it; `A.may a`, which borrows it and may count it;
    /// - `A.get _ a _ _`, an element that isn't counted; `A.or x a _ _`, that or `x`.
    fn once_in(body: FnBody) -> Vec<VarId> {
        let param = |x, borrow, ty| Param { x, borrow, ty };
        let params = vec![param(1, false, Object), param(2, true, Object)];
        let d = Decl::Fdecl {
            name: Name::from_dotted("T.f"),
            params: params.clone(),
            ty: Object,
            body,
            info: DeclInfo::default(),
        };
        let sigs = |f: &Name| {
            let f = f.to_string();
            let array = |borrow| param(1, borrow, Object);
            let any = param(2, true, TObject);
            let element = |default| Some(Element { array: 1, default });
            let (params, on_array, element) = match f.as_str() {
                "T.f" => (params.clone(), None, None),
                "A.set" | "A.fset" => {
                    let given = vec![array(false), param(2, false, TObject)];
                    (given, Some(OnArray::Changes(0)), None)
                }
                "A.make" => (vec![any], None, None),
                "A.size" => (vec![array(true)], Some(OnArray::Reads(0)), None),
                "A.may" => (vec![array(true)], None, None),
                "A.get" | "A.or" => {
                    let given = vec![any.clone(), array(true), any.clone(), any];
                    (given, None, element((f == "A.or").then_some(0)))
                }
                _ => return None,
            };
            Some(Rc::new(Sig {
                params,
                untouched: Vec::new(),
                c: f.starts_with("A."),
                ret: if f == "A.size" { UInt64 } else { Object },
                held: Vec::new(),
                held_ret: f == "A.make" || f == "A.fset",
                element,
                on_array,
                c_fn: None,
                counted: false,
            }))
        };
        let none = InFrame::default();
        let told = |f: &Name| sigs(f).map(|s| Rc::new(Sig::clone(&s).reading()));
        assert!(
            certify(&d, &none, &sigs).is_ok(),
            "{:?}",
            certify(&d, &none, &sigs)
        );
        let found = once(&d, &none, &told);
        assert!(certify_once(&d, &none, &found, &told).is_ok());
        // each other call that changes an array: with it the check says no
        for x in changes(&d, &told) {
            if !found.contains(&x) {
                let more = found.iter().copied().chain([x]).collect();
                let said = certify_once(&d, &none, &more, &told).unwrap_err();
                assert!(
                    said.contains("may be held by something else"),
                    "x_{x}: {said}"
                );
            }
        }
        let mut found: Vec<VarId> = found.into_iter().collect();
        found.sort_unstable();
        found
    }

    /// `let x := f ys`.
    fn array_call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        let ty = if f == "A.size" { UInt64 } else { Object };
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        Instr::Vdecl(x, ty, Expr::Fap(Name::from_dotted(f), ys))
    }

    /// No call.
    const NONE: [VarId; 0] = [];

    /// spec 048 FR18: an array that nobody else holds stays so while it is read, whatever it lends, and through each call that changes
    /// it. It's no more so once anything may count it.
    #[test]
    fn an_array_held_once_is_so_until_something_may_count_it() {
        let call = array_call;
        let one = || {
            Instr::Vdecl(
                3,
                Tagged,
                Expr::Lit(
                    LitVal::Num(crate::types::Nat::Small(1)),
                    crate::types::LitObj::default(),
                ),
            )
        };
        // `x_4` is an array of the function's own; `then` changes it, and `x_9` is returned
        let with = |then: Vec<Instr>| {
            let made = vec![one(), count_down(1), call(4, "A.make", &[3])];
            once_in(returning([made, then].concat(), 9))
        };
        let set = |x, a| call(x, "A.set", &[a, 3]);
        assert_eq!(with(vec![set(9, 4)]), [9]);
        assert_eq!(with(vec![set(5, 4), set(6, 5), set(9, 6)]), [5, 6, 9]);
        // read before each, and what was read is counted: that's another object
        let read = |x, a| call(x, "A.get", &[3, a, 3, 3]);
        let reads = vec![read(5, 4), set(6, 4), read(7, 6), count_up(7), set(8, 6)];
        let kept = [reads, vec![count_down(7), set(9, 8)]].concat();
        assert_eq!(with(kept), [6, 8, 9]);
        assert_eq!(with(vec![call(5, "A.size", &[4]), set(9, 4)]), [9]);
        for (what, before) in [
            (
                "counted",
                vec![count_up(4), call(5, "A.set", &[4, 3]), count_down(5)],
            ),
            ("borrowed", vec![call(5, "A.may", &[4]), count_down(5)]),
            // (it's counted where the other array hasn't the element)
            ("an element", vec![call(5, "A.or", &[4, 2, 3, 3])]),
            // (whoever has the pair gets to it)
            (
                "a field",
                vec![
                    Instr::Vdecl(
                        5,
                        TObject,
                        Expr::Ctor(list(1), vec![Arg::Var(4), Arg::Erased]),
                    ),
                    call(6, "A.may", &[5]),
                    count_down(6),
                    Instr::Vdecl(7, Object, Expr::Proj(0, 5)),
                    count_up(7),
                    count_down(5),
                ],
            ),
        ] {
            let array = if what == "a field" { 7 } else { 4 };
            assert_eq!(with([before, vec![set(9, array)]].concat()), NONE, "{what}");
        }
        // what the function is given may be anybody's; changed, it's an array of its own, if it is changed for certain
        let given = |f| once_in(returning(vec![one(), call(4, f, &[1, 3]), set(9, 4)], 9));
        assert_eq!(given("A.set"), NONE);
        assert_eq!(given("A.fset"), [9]);
        let borrowed = vec![one(), count_down(1), count_up(2), set(9, 2)];
        assert_eq!(once_in(returning(borrowed, 9)), NONE);
        // (asked once whether anything else holds it, and then read)
        let asked = FnBody {
            instrs: vec![one(), Instr::Vdecl(4, UInt8, Expr::IsShared(1))],
            term: by_bit(
                4,
                vec![
                    returning(vec![read(5, 1), set(6, 1), set(9, 6)], 9),
                    returning(vec![set(7, 1), set(8, 7)], 8),
                ],
            ),
        };
        assert_eq!(once_in(asked), [6, 9]);
    }

    /// A `case` on `x`, whose bit has these alternatives for 0 and 1.
    fn by_bit(x: VarId, alts: Vec<FnBody>) -> Terminal {
        let bit = |cidx| CtorInfo {
            name: Name::from_dotted(["Bool.false", "Bool.true"][cidx as usize]),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let alts = (0..).zip(alts);
        Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x,
            x_ty: UInt8,
            alts: alts.map(|(c, b)| Alt::Ctor(bit(c), b)).collect(),
        }
    }

    /// spec 048 FR18: a loop changes an array without a question where each way into it gives one that nobody else holds. Where one way
    /// doesn't, it asks each time.
    #[test]
    fn a_loop_changes_an_array_without_asking_if_each_way_in_gives_one() {
        let call = array_call;
        let jump = |instrs: Vec<Instr>, y| FnBody {
            instrs,
            term: Terminal::Jmp(1, vec![Arg::Var(y)]),
        };
        let flag = |x| Instr::Vdecl(x, UInt8, Expr::IsShared(2));
        // block 1 (x_10 : Object): x_12 := A.set x_10 x_3; and again, or return it
        let looped = |first: Vec<Instr>, y, second: Vec<Instr>, z, again: Vec<Instr>| {
            let param = Param {
                x: 10,
                borrow: false,
                ty: Object,
            };
            let step = vec![flag(11), call(12, "A.set", &[10, 3])];
            let body = FnBody {
                instrs: step,
                term: by_bit(11, vec![returning(vec![], 12), jump(again, 12)]),
            };
            let one = Expr::Lit(
                LitVal::Num(crate::types::Nat::Small(1)),
                crate::types::LitObj::default(),
            );
            once_in(FnBody {
                instrs: vec![
                    Instr::Vdecl(3, Tagged, one),
                    Instr::Jdecl(1, vec![param], body),
                    flag(4),
                ],
                term: by_bit(4, vec![jump(first, y), jump(second, z)]),
            })
        };
        let made = |x| vec![count_down(1), call(x, "A.make", &[3])];
        assert_eq!(looped(made(5), 5, made(6), 6, vec![]), [12]);
        // the first way in is walked first, and gives one held once
        assert_eq!(looped(made(5), 5, vec![], 1, vec![]), NONE);
        // the array is lent to somebody each time round
        let lent = vec![call(13, "A.may", &[12]), count_down(13)];
        assert_eq!(looped(made(5), 5, made(6), 6, lent), NONE);
    }

    /// spec 048 FR18: what a call returns is held once for certain only where the call goes to the second form. A block that two ways
    /// lead to changes the array of one of them, which nobody else holds, and of the other, which somebody may: so it asks. Behind it
    /// the first way goes on alone, and changes what it got there: that is asked about, too.
    #[test]
    fn what_a_call_returned_is_held_once_only_if_it_did_not_ask() {
        let call = array_call;
        let number = |x, n| {
            let n = LitVal::Num(crate::types::Nat::Small(n));
            Instr::Vdecl(x, UInt8, Expr::Lit(n, crate::types::LitObj::default()))
        };
        let behind = |f: &str| {
            let params = [(10, Object), (11, UInt8)].map(|(x, ty)| Param {
                x,
                borrow: false,
                ty,
            });
            let first = returning(vec![call(13, "A.set", &[12, 3])], 13);
            let body = FnBody {
                instrs: vec![call(12, f, &[10, 3])],
                term: by_bit(11, vec![first, returning(vec![], 12)]),
            };
            let jump = |instrs: Vec<Instr>, y, which: VarId| FnBody {
                instrs: [instrs, vec![number(which + 20, which.into())]].concat(),
                term: Terminal::Jmp(1, vec![Arg::Var(y), Arg::Var(which + 20)]),
            };
            let one = Expr::Lit(
                LitVal::Num(crate::types::Nat::Small(1)),
                crate::types::LitObj::default(),
            );
            let made = vec![count_down(1), call(5, "A.make", &[3])];
            once_in(FnBody {
                instrs: vec![
                    Instr::Vdecl(3, Tagged, one),
                    Instr::Jdecl(1, params.to_vec(), body),
                    Instr::Vdecl(4, UInt8, Expr::IsShared(2)),
                ],
                term: by_bit(4, vec![jump(made, 5, 0), jump(vec![], 1, 1)]),
            })
        };
        assert_eq!(behind("A.set"), NONE);
        assert_eq!(behind("A.fset"), [13]);
    }

    /// spec 048 FR4, DEC-9: what is given to one that takes it held once, and what is returned held once, is asked for where
    /// it stands: something new, a number, what the function itself was given so, and what such a call returned; and nothing
    /// that something else may hold.
    #[test]
    fn what_is_promised_to_be_held_once_is_asked_for_at_each_call_and_return() {
        let var = Arg::Var;
        let call =
            |x, f: &str, y| Instr::Vdecl(x, TObject, Expr::Fap(Name::from_dotted(f), vec![var(y)]));
        let new = |x, cidx| {
            let fields = vec![Arg::Erased; list(cidx).size as usize];
            Instr::Vdecl(x, TObject, Expr::Ctor(list(cidx), fields))
        };
        let given = |takes, before: Vec<Instr>, y| {
            let instrs = [before, vec![call(9, "T.takes", y)]].concat();
            promising(takes, false, returning(instrs, 9))
        };
        let returned = |takes, before, y| promising(takes, true, returning(before, y));
        let released = || vec![count_down(1)];
        let with = |before: Vec<Instr>, i: Instr| [before, vec![i]].concat();
        for asked in [&given as &dyn Fn(bool, Vec<Instr>, VarId) -> _, &returned] {
            assert_eq!(asked(true, vec![], 1), Ok(()));
            assert_eq!(asked(false, with(released(), new(3, 1)), 3), Ok(()));
            assert_eq!(asked(false, with(released(), new(3, 0)), 3), Ok(()));
            assert_eq!(asked(false, vec![call(3, "T.gives", 1)], 3), Ok(()));
            for (takes, before, y) in [
                // what may be anybody's
                (false, vec![], 1),
                (false, vec![call(3, "T.may", 1)], 3),
                // a borrowed one, counted once more
                (false, with(released(), count_up(2)), 2),
                // what the function was given held once, and somebody has a second reference to
                (true, vec![count_up(1), call(3, "T.may", 1)], 1),
            ] {
                let said = asked(takes, before, y).unwrap_err();
                assert!(said.contains("may be held by something else"), "{said}");
            }
        }
        // the function goes on with what it gave away
        let kept = given(true, vec![call(3, "T.takes", 1)], 1).unwrap_err();
        assert!(kept.contains("may be held by something else"), "{kept}");
        // whoever applies a closure gives it what may be anybody's
        let closed = |f: &str| {
            let made = Instr::Vdecl(3, TObject, Expr::Pap(Name::from_dotted(f), vec![]));
            promising(false, false, returning(with(released(), made), 3))
        };
        assert_eq!(closed("T.may"), Ok(()));
        assert_eq!(closed("T.gives"), Ok(()));
        let said = closed("T.takes").unwrap_err();
        assert!(said.contains("a closure is made of T.takes"), "{said}");
    }

    /// spec 048 FR9, DEC-9: what a function takes held once is changed without asking whether it is shared, once a `case`
    /// has found that it is an object, or somebody has asked that all the same: it may be a number. What the alternative for the
    /// number does is checked too.
    #[test]
    fn what_is_held_once_is_changed_where_it_is_known_to_be_an_object() {
        let write = || {
            vec![
                Instr::Vdecl(3, TObject, Expr::Proj(0, 1)),
                count_down(3),
                Instr::Set(1, 0, Arg::Erased),
            ]
        };
        let case = |x, x_ty, alts: Vec<(CtorInfo, FnBody)>| Terminal::Case {
            tid: Name::from_dotted("T.L").into(),
            x,
            x_ty,
            alts: alts.into_iter().map(|(c, b)| Alt::Ctor(c, b)).collect(),
        };
        let by_case = |nil: Vec<Instr>, cons: FnBody| {
            let alts = vec![(list(0), returning(nil, 1)), (list(1), cons)];
            FnBody {
                instrs: vec![],
                term: case(1, TObject, alts),
            }
        };
        let changed = || by_case(vec![], returning(write(), 1));
        assert_eq!(promising(true, true, changed()), Ok(()));
        assert!(promising(false, false, changed()).is_err());
        // asked all the same: the other alternative is never entered, and with nothing promised it is looked at
        let wrong = vec![count_down(2)];
        let asked = || {
            let bit = |cidx| CtorInfo {
                size: 0,
                cidx,
                ..list(0)
            };
            let alts = vec![
                (bit(0), returning(write(), 1)),
                (bit(1), returning(wrong.clone(), 1)),
            ];
            by_case(
                vec![],
                FnBody {
                    instrs: vec![Instr::Vdecl(4, UInt8, Expr::IsShared(1))],
                    term: case(4, UInt8, alts),
                },
            )
        };
        assert_eq!(promising(true, true, asked()), Ok(()));
        assert!(promising(false, false, asked()).is_err());
        // before the `case`: written into, given another tag, freed as a cell
        for i in [
            Instr::Set(1, 0, Arg::Erased),
            Instr::SetTag(1, 1),
            Instr::Del(1),
        ] {
            let said = |before: Vec<Instr>| {
                let instrs = [before, vec![i.clone(), count_up(2)]].concat();
                promising(true, false, returning(instrs, 2))
            };
            let unasked = said(vec![]).unwrap_err();
            assert!(unasked.contains("may be a number"), "{unasked}");
            // (as the cell of a boxed number is written into, which no `case` tells from others)
            let shared = said(vec![Instr::Vdecl(4, UInt8, Expr::IsShared(1))]);
            assert!(!shared.is_err_and(|e| e.contains("may be a number")));
        }
        // the alternative for the number
        let said = promising(true, true, by_case(wrong, returning(vec![], 1))).unwrap_err();
        assert!(said.contains("it is only borrowed"), "{said}");
    }
}
