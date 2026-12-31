//! What a function takes out of an object that it goes on reading (spec 015 FR124).
//!
//! `{ s with table := s.table.insert x }` with another read of `s` behind the insert: Lean's compiler counts the table once more before the call, for
//! `s` holds it too, so whoever changes it makes a copy, of which nobody sees the first one again. Here the function asks whether anybody else holds
//! `s`. If not, it takes the table's reference out of the field, which holds a 0 from then on.
//!
//! Which places these are is found here; whether the new code does what the old one does, [`own::taken`](super::own::taken) says.

#![forbid(unsafe_code)]

use super::own::{Sigs, Site, Take, answer};
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::rename::Numbers;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, Param, Terminal, VarId,
};
use slean_base::name;

/// What gives a variable its value.
#[derive(Clone, Copy)]
enum Of<'a> {
    Param(&'a Param),
    Let(&'a IrType, &'a Expr),
}

/// What's known of a variable by the code alone.
#[derive(Clone, Copy)]
struct Var<'a> {
    of: Of<'a>,
    /// Where it begins, in the order of the code.
    begins: u32,
    /// The function counts it somewhere.
    counted: bool,
}

/// A function's variables and its join points, each by its number.
#[derive(Default)]
pub(super) struct Names<'a> {
    vars: FxMap<VarId, Var<'a>>,
    /// The code of each join point, and where that begins. On the way to a jump, what's in scope at the join point too is what began before it.
    points: FxMap<JoinPointId, (&'a [Param], &'a FnBody, u32)>,
    begun: u32,
}

impl<'a> Names<'a> {
    pub(super) fn of(params: &'a [Param], b: &'a FnBody) -> Names<'a> {
        let mut to = Names::default();
        to.params(params);
        to.body(b);
        to
    }

    fn params(&mut self, ps: &'a [Param]) {
        for p in ps {
            self.var(p.x, Of::Param(p));
        }
    }

    fn var(&mut self, x: VarId, of: Of<'a>) {
        let is = Var {
            of,
            begins: self.begun,
            counted: false,
        };
        self.vars.insert(x, is);
        self.begun += 1;
    }

    fn body(&mut self, b: &'a FnBody) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(z, ty, e) => self.var(*z, Of::Let(ty, e)),
                Instr::Jdecl(j, ps, jb) => {
                    self.points.insert(*j, (ps, jb, self.begun));
                    self.params(ps);
                    self.body(jb);
                }
                Instr::Inc { x, .. } => {
                    if let Some(v) = self.vars.get_mut(x) {
                        v.counted = true;
                    }
                }
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| self.body(a.body()));
        }
    }

    /// Whose field `y` is, and which one.
    fn field(&self, y: VarId) -> Option<(VarId, u32)> {
        match self.vars.get(&y)?.of {
            Of::Let(ty, Expr::Proj(i, x)) if is_obj(ty) => Some((*x, *i)),
            _ => None,
        }
    }

    /// Whether the function may have a reference of its own to what `x` holds, at some place.
    fn may_own(&self, x: VarId, sigs: &Sigs) -> bool {
        self.vars.get(&x).is_some_and(|v| match v.of {
            Of::Param(p) => v.counted || !p.borrow && is_obj(&p.ty),
            Of::Let(ty, e) => v.counted || gives(ty, e, sigs),
        })
    }

    pub(super) fn get(&self, j: &JoinPointId) -> Option<(&'a [Param], &'a FnBody)> {
        self.points.get(j).map(|(ps, b, _)| (*ps, *b))
    }

    /// The names that what `of` hold has in join point `j`, which has the parameters `ps` and is given `ys`.
    fn there(&self, j: &JoinPointId, ps: &[Param], ys: &[Arg], of: &[VarId]) -> Vec<VarId> {
        let begins = self.points.get(j).map(|p| p.2);
        let still = |x: &&VarId| {
            self.vars.get(x).map(|v| v.begins) < begins && ps.iter().all(|p| p.x != **x)
        };
        let given = ps.iter().zip(ys).filter_map(|(p, y)| match y {
            Arg::Var(y) if of.contains(y) => Some(p.x),
            _ => None,
        });
        let mut now: Vec<VarId> = of.iter().filter(still).copied().chain(given).collect();
        now.sort_unstable();
        now
    }
}

/// A place in a body: what's left of its instructions, and its end.
pub(super) type At<'a> = (&'a [Instr], &'a Terminal);

pub(super) fn at(b: &FnBody) -> At<'_> {
    (&b.instrs, &b.term)
}

pub(super) fn is_obj(t: &IrType) -> bool {
    matches!(t, IrType::Object | IrType::TObject)
}

/// What an instruction, or a jump, does with a variable that it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// It gives one reference away.
    Gives,
    /// It looks at the object, or gives it to somebody who does, after the references have been given away.
    Looks,
}

/// What `i` does with the variables that it names, counts and releases left out.
fn uses(i: &Instr, sigs: &Sigs, f: &mut dyn FnMut(Use, VarId)) {
    let mut all = |u: Use, ys: &[Arg]| {
        for y in ys {
            if let Arg::Var(y) = y {
                f(u, *y);
            }
        }
    };
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(_, ys) | Expr::Pap(_, ys) => all(Use::Gives, ys),
            Expr::Ap(x, ys) => {
                all(Use::Gives, ys);
                f(Use::Gives, *x);
            }
            Expr::Fap(g, ys) => {
                let sig = sigs(g);
                let borrows = |k: usize| {
                    let s = sig.as_ref()?;
                    Some(s.element.is_some() || s.params.get(k)?.borrow)
                };
                for (k, y) in ys.iter().enumerate() {
                    let y = std::slice::from_ref(y);
                    match borrows(k) {
                        Some(true) => all(Use::Looks, y),
                        _ => all(Use::Gives, y),
                    }
                }
            }
            Expr::Reuse(x, _, _, ys) => {
                all(Use::Gives, ys);
                f(Use::Looks, *x);
            }
            Expr::Reset(_, x)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Box(_, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => f(Use::Looks, *x),
            Expr::Lit(..) => {}
        },
        Instr::Set(x, _, y) => {
            all(Use::Gives, std::slice::from_ref(y));
            f(Use::Looks, *x);
        }
        Instr::SetTag(x, _) | Instr::USet(x, ..) | Instr::SSet(x, ..) => f(Use::Looks, *x),
        Instr::Jdecl(..) | Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) => {}
    }
}

/// Whether `i` gives one of `xs` to a function or a closure.
fn is_given(i: &Instr, xs: &[VarId]) -> bool {
    match i {
        Instr::Vdecl(_, _, Expr::Fap(_, ys) | Expr::Ap(_, ys)) => ys
            .iter()
            .any(|y| matches!(y, Arg::Var(y) if xs.contains(y))),
        _ => false,
    }
}

/// The same of a jump with the arguments `ys` to a join point with the parameters `ps`.
fn passes(ps: &[Param], ys: &[Arg], f: &mut dyn FnMut(Use, VarId)) {
    for (p, y) in ps.iter().zip(ys) {
        if let Arg::Var(y) = y {
            f(if p.borrow { Use::Looks } else { Use::Gives }, *y);
        }
    }
}

/// What's known at a place: of each variable that is an object's field, which one of whom; and how many references the function holds under each name.
#[derive(Clone, Default, PartialEq)]
pub(super) struct Known {
    fields: FxMap<VarId, (VarId, u32)>,
    own: FxMap<VarId, u64>,
}

impl Known {
    /// What's known where one comes to with this, and with `other` too.
    fn meet(&mut self, other: &Known) {
        self.fields.retain(|y, at| other.fields.get(y) == Some(at));
        self.own.retain(|x, n| {
            *n = (*n).min(other.own.get(x).copied().unwrap_or(0));
            *n > 0
        });
    }

    /// `n` references to what `x` holds go.
    fn less(&mut self, x: VarId, n: u64) {
        match self.own.get_mut(&x) {
            Some(own) if *own > n => *own -= n,
            _ => self.gone(x),
        }
    }

    fn gone(&mut self, x: VarId) {
        self.own.remove(&x);
        self.fields.retain(|_, (of, _)| *of != x);
    }

    /// The names under which the function holds references.
    pub(super) fn owned(&self) -> impl Iterator<Item = VarId> {
        self.own.keys().copied()
    }

    pub(super) fn params(&mut self, ps: &[Param]) {
        let own = ps.iter().filter(|p| !p.borrow && is_obj(&p.ty));
        self.own.extend(own.map(|p| (p.x, 1)));
    }

    /// What's known behind `i`.
    pub(super) fn step(&mut self, i: &Instr, sigs: &Sigs) {
        uses(i, sigs, &mut |u, x| {
            if u == Use::Gives {
                self.less(x, 1);
            }
        });
        match i {
            Instr::Vdecl(z, ty, e) => match e {
                Expr::Proj(j, x) if is_obj(ty) => _ = self.fields.insert(*z, (*x, *j)),
                _ => {
                    if let Expr::Reuse(x, ..) | Expr::Reset(_, x) = e {
                        self.gone(*x);
                    }
                    if gives(ty, e, sigs) {
                        self.own.insert(*z, 1);
                    }
                }
            },
            Instr::Set(x, j, _) => self.fields.retain(|_, of| *of != (*x, *j)),
            Instr::Inc { x, n, .. } => *self.own.entry(*x).or_default() += u64::from(*n),
            Instr::Dec { x, n, .. } => self.less(*x, u64::from(*n)),
            Instr::Del(x) => self.gone(*x),
            _ => {}
        }
    }
}

/// Whether the function has a reference of its own to what `e`, a `ty`, gives: not to a field, a constant, or what an array lends.
fn gives(ty: &IrType, e: &Expr, sigs: &Sigs) -> bool {
    let lent = match e {
        Expr::Proj(..) => true,
        Expr::Fap(f, ys) => ys.is_empty() || sigs(f).is_some_and(|s| s.element.is_some()),
        _ => false,
    };
    is_obj(ty) && !lent
}

/// What's known where each join point is entered, from all who jump there.
struct Entries<'a> {
    names: &'a Names<'a>,
    sigs: &'a Sigs<'a>,
    at: FxMap<JoinPointId, Known>,
}

/// What's known where each join point of `b`, a function's body, is entered, where `known` is at its start.
pub(super) fn entries(
    names: &Names,
    sigs: &Sigs,
    b: &FnBody,
    known: Known,
) -> FxMap<JoinPointId, Known> {
    let mut to = Entries {
        names,
        sigs,
        at: FxMap::default(),
    };
    to.walk(b, known);
    to.at
}

impl Entries<'_> {
    fn walk(&mut self, b: &FnBody, mut known: Known) {
        for i in &b.instrs {
            known.step(i, self.sigs);
        }
        match &b.term {
            Terminal::Case { alts, .. } => {
                alts.iter().for_each(|a| self.walk(a.body(), known.clone()));
            }
            Terminal::Jmp(j, ys) => {
                if let Some((ps, _)) = self.names.get(j) {
                    passes(ps, ys, &mut |u, y| {
                        if u == Use::Gives {
                            known.less(y, 1);
                        }
                    });
                    known.params(ps);
                }
                match self.at.get_mut(j) {
                    Some(there) => there.meet(&known),
                    None => _ = self.at.insert(*j, known),
                }
            }
            Terminal::Ret(_) | Terminal::Unreachable => {}
        }
        // (who jumps to a join point stands behind it, or in it)
        for i in b.instrs.iter().rev() {
            if let Instr::Jdecl(j, _, jb) = i {
                while let Some(known) = self.at.get(j).cloned() {
                    self.walk(jb, known.clone());
                    if self.at.get(j) == Some(&known) {
                        break;
                    }
                }
            }
        }
    }
}

/// Whether nobody reads field `i` of an object any more, but to release it.
struct Unread<'a> {
    names: &'a Names<'a>,
    sigs: &'a Sigs<'a>,
    i: u32,
    /// The join points that one has come to, and by which names they have the object.
    seen: FxSet<(JoinPointId, Vec<VarId>)>,
}

impl Unread<'_> {
    fn at(&mut self, (instrs, term): At<'_>, of: &[VarId]) -> bool {
        let is = |x: &VarId| of.contains(x);
        for (k, instr) in instrs.iter().enumerate() {
            // (a reader of its other fields or of its numbers, or who asks who else holds it)
            let looks_past = match instr {
                Instr::Vdecl(z, _, Expr::Proj(j, _)) => {
                    let released =
                        matches!(instrs.get(k + 1), Some(Instr::Dec { x, n: 1, .. }) if x == z);
                    *j != self.i || released
                }
                Instr::Vdecl(_, _, e) => matches!(
                    e,
                    Expr::UProj(..) | Expr::SProj(..) | Expr::IsShared(_) | Expr::Reuse(..)
                ),
                _ => true,
            };
            let mut read = false;
            // (a call that isn't given it doesn't read it: most of them, and what a function borrows takes long to find out)
            if is_given(instr, of) || !matches!(instr, Instr::Vdecl(_, _, Expr::Fap(..))) {
                uses(instr, self.sigs, &mut |u, x| {
                    read |= is(&x) && !(u == Use::Looks && looks_past);
                });
            }
            if read {
                return false;
            }
            match instr {
                Instr::Vdecl(_, _, Expr::Reuse(x, _, left, _)) if is(x) => {
                    return !left.fields.contains(&self.i);
                }
                Instr::Set(x, j, _) if is(x) && *j == self.i => return true,
                Instr::Inc { x, .. } if is(x) => return false,
                Instr::Dec { x, .. } | Instr::Del(x) if is(x) => return true,
                _ => {}
            }
        }
        match term {
            Terminal::Case { alts, .. } => alts.iter().all(|a| self.at(at(a.body()), of)),
            // (where the object is there still, nothing comes this way: the check sees that, by what the `case`s before have asked)
            Terminal::Ret(y) => !matches!(y, Arg::Var(y) if is(y)),
            Terminal::Unreachable => true,
            Terminal::Jmp(j, ys) => {
                let Some((ps, b)) = self.names.get(j) else {
                    return false;
                };
                let now = self.names.there(j, ps, ys, of);
                !self.seen.insert((*j, now.clone())) || self.at(at(b), &now)
            }
        }
    }
}

/// Whether somebody asks on some way who else holds what `ys` hold while the object `xs` is still there: this function, or one that it's given to.
struct Asked<'a> {
    names: &'a Names<'a>,
    sigs: &'a Sigs<'a>,
    seen: FxSet<(JoinPointId, Vec<VarId>, Vec<VarId>)>,
}

impl Asked<'_> {
    fn at(&mut self, (instrs, term): At<'_>, xs: &[VarId], ys: &[VarId]) -> bool {
        for i in instrs {
            let mut given = false;
            if is_given(i, ys) {
                uses(i, self.sigs, &mut |u, y| {
                    given |= u == Use::Gives && ys.contains(&y);
                });
            }
            match i {
                _ if given => return true,
                Instr::Vdecl(_, _, Expr::IsShared(y) | Expr::Reset(_, y)) if ys.contains(y) => {
                    return true;
                }
                Instr::Vdecl(_, _, Expr::Reset(_, x) | Expr::Reuse(x, ..))
                | Instr::Dec { x, .. }
                | Instr::Del(x)
                    if xs.contains(x) =>
                {
                    return false;
                }
                _ => {}
            }
        }
        match term {
            Terminal::Case { alts, .. } => alts.iter().any(|a| self.at(at(a.body()), xs, ys)),
            Terminal::Ret(_) | Terminal::Unreachable => false,
            Terminal::Jmp(j, zs) => {
                let Some((ps, b)) = self.names.get(j) else {
                    return false;
                };
                let after = |of: &[VarId]| self.names.there(j, ps, zs, of);
                let (xs, ys) = (after(xs), after(ys));
                self.seen.insert((*j, xs.clone(), ys.clone())) && self.at(at(b), &xs, &ys)
            }
        }
    }
}

/// The counts of the code that are ones to leave out where the function has the object, and nobody else does: each by its number among the instructions. That
/// goes by the code alone, and few functions have one.
struct Counts<'a> {
    names: &'a Names<'a>,
    sigs: &'a Sigs<'a>,
    /// How many instructions come before this one.
    before: u32,
    found: FxSet<u32>,
}

impl Counts<'_> {
    /// Whether the count of `y`, field `i` of the object `x`, is one; `rest`: what comes behind it.
    fn is(&self, rest: At<'_>, x: VarId, y: VarId, i: u32) -> bool {
        let mut asked = Asked {
            names: self.names,
            sigs: self.sigs,
            seen: FxSet::default(),
        };
        let mut unread = Unread {
            names: self.names,
            sigs: self.sigs,
            i,
            seen: FxSet::default(),
        };
        asked.at(rest, &[x], &[y]) && unread.at(rest, &[x])
    }

    fn body(&mut self, b: &FnBody) {
        for (k, i) in b.instrs.iter().enumerate() {
            if let Some(y) = counted(i)
                && let Some((x, field)) = self.names.field(y)
                && self.names.may_own(x, self.sigs)
                && self.is((&b.instrs[k + 1..], &b.term), x, y, field)
            {
                self.found.insert(self.before);
            }
            self.before += 1;
            if let Instr::Jdecl(_, _, jb) = i {
                self.body(jb);
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| self.body(a.body()));
        }
    }
}

/// What `i` counts once more, if that's all it does.
fn counted(i: &Instr) -> Option<VarId> {
    match i {
        Instr::Inc {
            x,
            n: 1,
            persistent: false,
            ..
        } => Some(*x),
        _ => None,
    }
}

struct Taking<'a> {
    sigs: &'a Sigs<'a>,
    entries: FxMap<JoinPointId, Known>,
    numbers: Numbers,
    /// Which counts may go, by their number among the instructions.
    may: &'a dyn Fn(u32) -> bool,
    /// How many instructions come before this one.
    before: u32,
    places: Places,
}

impl Taking<'_> {
    fn body(&mut self, (instrs, term): At<'_>, mut known: Known) -> FnBody {
        let mut out = Vec::with_capacity(instrs.len());
        for (k, i) in instrs.iter().enumerate() {
            // the counts that stand beside one another here, of fields of one object
            let mut takes: Vec<Take> = Vec::new();
            let mut of = None;
            while let Some(y) = instrs.get(k + takes.len()).and_then(counted)
                && let Some(&(x, i)) = known.fields.get(&y)
                && *of.get_or_insert(x) == x
                && known.own.contains_key(&x)
                && takes.iter().all(|t| t.i != i)
                && (self.may)(self.before + takes.len() as u32)
            {
                takes.push(Take { y, i });
            }
            if let (Some(x), false) = (of, takes.is_empty()) {
                for t in &takes {
                    known.fields.remove(&t.y);
                    *known.own.entry(t.y).or_default() += 1;
                }
                let counts = &instrs[k..k + takes.len()];
                let first = self.before;
                self.before += takes.len() as u32;
                self.places.counts.extend(first..self.before);
                let rest = self.body((&instrs[k + takes.len()..], term), known);
                let (j, f) = (self.numbers.jp(), self.numbers.var());
                out.push(Instr::Jdecl(j, Vec::new(), rest));
                out.push(Instr::Vdecl(f, IrType::UInt8, Expr::IsShared(x)));
                let jump = |instrs| FnBody {
                    instrs,
                    term: Terminal::Jmp(j, Vec::new()),
                };
                let alone = takes.iter().map(|t| Instr::Set(x, t.i, Arg::Erased));
                let term = asks(f, jump(alone.collect()), jump(counts.to_vec()));
                self.places.sites.push(Site { j, x, takes });
                return FnBody { instrs: out, term };
            }
            self.before += 1;
            known.step(i, self.sigs);
            out.push(match i {
                Instr::Jdecl(j, ps, jb) => {
                    let known = self.entries.get(j).cloned().unwrap_or_default();
                    Instr::Jdecl(*j, ps.clone(), self.body(at(jb), known))
                }
                i => i.clone(),
            });
        }
        let term = match term {
            Terminal::Case { tid, x, x_ty, alts } => {
                let mut to = |b: &FnBody| self.body(at(b), known.clone());
                let alts = alts.iter().map(|a| match a {
                    Alt::Ctor(c, b) => Alt::Ctor(c.clone(), to(b)),
                    Alt::Default(b) => Alt::Default(to(b)),
                });
                Terminal::Case {
                    tid: tid.clone(),
                    x: *x,
                    x_ty: x_ty.clone(),
                    alts: alts.collect(),
                }
            }
            t => t.clone(),
        };
        FnBody { instrs: out, term }
    }
}

/// `case x of | false → no | true → yes`.
pub(super) fn asks(x: VarId, no: FnBody, yes: FnBody) -> Terminal {
    let way = |name, cidx, b| {
        let bit = CtorInfo {
            name: Name::from(name),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        Alt::Ctor(bit, b)
    };
    Terminal::Case {
        tid: answer(),
        x,
        x_ty: IrType::UInt8,
        alts: vec![
            way(name!("Bool.false"), 0, no),
            way(name!("Bool.true"), 1, yes),
        ],
    }
}

/// The places where a function takes fields out.
#[derive(Default)]
pub struct Places {
    pub sites: Vec<Site>,
    /// The counts of the old code that they're for, by their number among its instructions.
    pub counts: Vec<u32>,
}

/// `d` with that, and where. `may`: whether the count of that number may go.
pub fn take(d: &Decl, sigs: &Sigs, may: &dyn Fn(u32) -> bool) -> Option<(Decl, Places)> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = d
    else {
        return None;
    };
    let code = Names::of(params, body);
    let mut counts = Counts {
        names: &code,
        sigs,
        before: 0,
        found: FxSet::default(),
    };
    counts.body(body);
    if counts.found.is_empty() {
        return None;
    }
    let mut known = Known::default();
    known.params(params);
    let entries = entries(&code, sigs, body, known.clone());
    let mut t = Taking {
        sigs,
        entries,
        numbers: Numbers::after(params, body),
        may: &|k| counts.found.contains(&k) && may(k),
        before: 0,
        places: Places::default(),
    };
    let new = t.body(at(body), known);
    if t.places.sites.is_empty() {
        return None;
    }
    let new = Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: new,
        info: t.numbers.note(info),
    };
    Some((new, t.places))
}
