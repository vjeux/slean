//! spec 048 FR22: whether new code that takes a field out of an object which only the function holds does what the old code does, which counts what's in the field
//! once more: `proofs/ir-ownership/Own/Taken.lean` and the checks of `Unread.lean` and `Forget.lean`, function by function under their names. What's proved of a
//! program of such functions (`Own.taken_ok`): each call returns the same value.

use super::{
    Certificate, Checker, Entry, Res, Second, Sigs, St, Val, alt_body, arg_var, certified, first,
};
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{Alt, Arg, CaseOf, Decl, Expr, FnBody, Instr, JoinPointId, Terminal, VarId};

/// A place in the new code (`Own.Site`), by the join point behind it: the object, and what's taken out of it there.
#[derive(Clone, Debug)]
pub struct Site {
    pub j: JoinPointId,
    pub x: VarId,
    pub takes: Vec<Take>,
}

/// What a place's `case` on the answer to its question is on.
pub fn answer() -> CaseOf {
    Name::from_dotted("Bool").into()
}

/// A field that's taken out, and the variable that holds what the function has counted of it.
#[derive(Clone, Copy, Debug)]
pub struct Take {
    pub y: VarId,
    pub i: u32,
}

/// Which variable holds the object at each join point where a field of it is hidden.
struct Who {
    at: FxMap<JoinPointId, VarId>,
    /// Those that are still to be looked at.
    todo: Vec<JoinPointId>,
}

/// Which variable holds the object at which join point ([`Who`]), sorted.
type Holders = Vec<(JoinPointId, VarId)>;

/// What the check goes by, as far as it has come: what the proved one is given with the two codes (`Own.takesOk`).
#[derive(Default)]
pub struct Found {
    cert: Option<Certificate>,
    /// The places, and of each field who holds the object where.
    sites: Vec<(Site, Vec<Holders>)>,
    released: Vec<VarId>,
    flags: Vec<VarId>,
}

impl Found {
    /// This one, or, where the check has come to no certificate, what `other` goes by at the places of this one.
    pub fn or(mut self, other: &Found) -> Found {
        if self.cert.is_none() {
            let who = |s: &Site| {
                other
                    .sites
                    .iter()
                    .find(|(o, _)| o.j == s.j)
                    .map(|(_, w)| w.clone())
            };
            for (s, holders) in &mut self.sites {
                *holders = who(s).unwrap_or_default();
            }
            self.cert.clone_from(&other.cert);
        }
        self
    }
}

impl std::fmt::Display for Found {
    /// As `TakeReading.lean` reads it: tokens, and each list behind its length.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.sites.len())?;
        for (s, who) in &self.sites {
            write!(f, " {} {} {}", s.j, s.x, s.takes.len())?;
            for (k, t) in s.takes.iter().enumerate() {
                let who = who.get(k).map_or(&[][..], |w| w);
                write!(f, " {} {} {}", t.y, t.i, who.len())?;
                who.iter().try_for_each(|(j, x)| write!(f, " {j} {x}"))?;
            }
        }
        for xs in [&self.released, &self.flags] {
            write!(f, " {}", xs.len())?;
            xs.iter().try_for_each(|x| write!(f, " {x}"))?;
        }
        match &self.cert {
            Some(c) => write!(f, " {c}"),
            None => write!(f, " 0"),
        }
    }
}

impl Site {
    /// A state behind the place, `x` whole again: so it's the same on both ways there. `None`: it is, or can't be.
    pub(super) fn whole(&self, p: &St) -> Option<St> {
        match p.env.get(&self.x) {
            Some(&Val::Ref(s)) if p.objs[s].opened => {
                let mut p = p.clone();
                p.close_v(Val::Ref(s)).ok()?;
                Some(p)
            }
            _ => None,
        }
    }

    /// What the way knows on which the field wasn't taken out, and the other one doesn't: what's in it, that `x` keeps that alive, and who else holds `x`.
    pub(super) fn forget(&self, q: &mut Entry) {
        let of = |q: &Entry, x: VarId| match q.env.iter().find(|(y, _)| *y == x) {
            Some((_, Val::Ref(s))) => Some(*s),
            _ => None,
        };
        let Some(o) = of(q, self.x).filter(|o| !q.objs[*o].opened) else {
            return;
        };
        q.objs[o].once = false;
        for t in &self.takes {
            q.objs[o].slots.retain(|(i, _)| *i != t.i);
            if let Some(r) = of(q, t.y) {
                q.objs[r].lenders.retain(|l| *l != o);
            }
        }
    }
}

/// What an instruction does with an object whose field nobody may read (`Own.hides`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum After {
    /// The field is there still.
    Hidden,
    /// The object is gone, or has another field there.
    Over,
}

struct Taken<'a> {
    c: Checker<'a>,
    cert: Certificate,
    sites: FxMap<JoinPointId, &'a Site>,
    /// The variables that hold what was in a field and are released at once.
    released: FxSet<VarId>,
}

fn one<'a>(i: &'a Instr, f: &mut dyn FnMut(&'a VarId)) {
    let args = |ys: &'a [Arg], f: &mut dyn FnMut(&'a VarId)| {
        for y in ys {
            if let Arg::Var(y) = y {
                f(y);
            }
        }
    };
    match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => args(ys, f),
            Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                f(x);
                args(ys, f);
            }
            Expr::Reset(_, x)
            | Expr::Proj(_, x)
            | Expr::UProj(_, x)
            | Expr::SProj(_, _, x)
            | Expr::Box(_, x)
            | Expr::Unbox(x)
            | Expr::IsShared(x) => f(x),
            Expr::Lit(..) => {}
        },
        Instr::Jdecl(..) => {}
        Instr::Set(x, _, y) => {
            f(x);
            args(std::slice::from_ref(y), f);
        }
        Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => {
            f(x);
            f(y);
        }
        Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => f(x),
    }
}

/// Whether the code reads none of the variables `z`, but for a release of one right behind its binding (`Own.cleanB`; that of its join points isn't looked at).
fn clean(z: &FxSet<VarId>, b: &FnBody) -> bool {
    let mut now = None;
    for i in &b.instrs {
        let mut reads = false;
        one(i, &mut |y| reads |= z.contains(y));
        let releases = matches!(i, Instr::Dec { x, n: 1, .. } if now == Some(*x));
        if reads && !releases {
            return false;
        }
        now = match i {
            Instr::Vdecl(x, ..) => Some(*x),
            _ => None,
        };
    }
    let arg = |a: &Arg| arg_var(a).is_none_or(|y| !z.contains(&y));
    match &b.term {
        Terminal::Ret(y) => arg(y),
        Terminal::Jmp(_, ys) => ys.iter().all(arg),
        Terminal::Unreachable => true,
        Terminal::Case { x, alts, .. } => {
            !z.contains(x) && alts.iter().all(|a| clean(z, alt_body(a)))
        }
    }
}

/// Whether `y` holds object `s` (`Own.itself`).
fn is_it(p: &St, s: usize, y: VarId) -> bool {
    p.env.get(&y) == Some(&Val::Ref(s))
}

/// Whether `y` holds something that's there and isn't `s` (`Own.other`).
fn other(p: &St, s: usize, y: VarId) -> bool {
    match p.env.get(&y) {
        Some(Val::Ref(t)) => *t != s && p.alive(*t),
        Some(Val::Imm(_) | Val::Flag(_)) => true,
        None => false,
    }
}

/// Whether `x` holds a number, or a tagged scalar (`Own.notThere`).
fn is_number(p: &St, x: VarId) -> bool {
    match p.env.get(&x) {
        Some(Val::Imm(_)) => true,
        Some(Val::Ref(s)) => p.objs[*s].immediate,
        _ => false,
    }
}

/// The object that `x` holds, if the function has a reference to it (`Own.holder`).
fn holder(p: &St, x: VarId) -> Option<usize> {
    match p.env.get(&x) {
        Some(Val::Ref(s)) if p.objs[*s].own > 0 => Some(*s),
        _ => None,
    }
}

impl Taken<'_> {
    /// What instruction `ins`, in state `p`, does with object `s`, whose field `i` nobody may read; `None`: it may read it.
    fn hides(&self, i: u32, x: VarId, p: &St, s: usize, ins: &Instr) -> Option<After> {
        use After::{Hidden, Over};
        let other = |y: &VarId| other(p, s, *y);
        let is_it = |y: &VarId| is_it(p, s, *y);
        let others = |ys: &[Arg]| ys.iter().filter_map(arg_var).all(|y| other(&y));
        let then = |b: bool, a: After| b.then_some(a);
        match ins {
            Instr::Vdecl(z, ..) if *z == x => None,
            Instr::Vdecl(z, ty, e) => match e {
                Expr::Fap(f, ys) if let Some((d, y)) = self.c.element_of(f, ys) => {
                    then(other(&y) && others(&[d]), Hidden)
                }
                Expr::Fap(_, ys) if ys.is_empty() => Some(Hidden),
                // (the function has its reference still while the call runs: `Own.keeps`)
                Expr::Fap(f, ys) => {
                    let mut q = p.clone();
                    q.tidy();
                    let gave = q.give(&*self.c.sig(f).ok()?, ys);
                    then(others(ys) && gave.is_ok() && q.objs[s].own > 0, Hidden)
                }
                Expr::Ap(f, ys) => then(other(f) && others(ys), Hidden),
                Expr::Proj(k, y) => {
                    let hidden = *k != i || super::is_obj(ty) && self.released.contains(z);
                    then(other(y) || is_it(y) && hidden, Hidden)
                }
                Expr::IsShared(y) | Expr::UProj(_, y) | Expr::SProj(_, _, y) => {
                    then(other(y) || is_it(y), Hidden)
                }
                Expr::Unbox(y) => then(other(y) || super::small(ty) && is_it(y), Hidden),
                Expr::Reuse(y, _, left, _) if is_it(y) => then(!left.fields.contains(&i), Over),
                Expr::Reuse(y, ..) => then(other(y), Hidden),
                Expr::Reset(..) => None,
                Expr::Ctor(..) | Expr::Pap(..) | Expr::Box(..) | Expr::Lit(..) => Some(Hidden),
            },
            Instr::Jdecl(..) => Some(Hidden),
            Instr::Set(y, k, _) if is_it(y) => Some(if *k == i { Over } else { Hidden }),
            Instr::Set(y, ..) | Instr::Inc { x: y, .. } => then(other(y), Hidden),
            Instr::SetTag(y, _) | Instr::USet(y, ..) | Instr::SSet(y, ..) => {
                then(other(y) || is_it(y), Hidden)
            }
            Instr::Dec { x: y, n, .. } if is_it(y) => then(*n == 1, Over),
            Instr::Del(y) if is_it(y) => Some(Over),
            Instr::Dec { x: y, .. } | Instr::Del(y) => then(other(y), Hidden),
        }
    }

    /// Whether `b`, from state `p`, never reads field `i` of the object of `x` but to release it, until the object is gone or has another field there
    /// (`Own.hidB`).
    fn hid(&self, who: &mut Who, i: u32, x: VarId, mut p: St, b: &FnBody) -> Res<bool> {
        for ins in &b.instrs {
            let Some(s) = holder(&p, x) else {
                return Ok(false);
            };
            match self.hides(i, x, &p, s, ins) {
                Some(After::Hidden) => {
                    self.c.step(&mut p, ins)?;
                    if p.objs[s].own == 0 {
                        return Ok(false);
                    }
                }
                Some(After::Over) => return Ok(true),
                None => return Ok(false),
            }
        }
        match &b.term {
            Terminal::Ret(_) => Ok(false),
            Terminal::Unreachable => Ok(true),
            Terminal::Case { x: y, alts, .. } => {
                let Some(s) = holder(&p, x) else {
                    return Ok(false);
                };
                if !(other(&p, s, *y) || is_it(&p, s, *y)) {
                    return Ok(false);
                }
                self.each_way(&p, *y, alts, &mut |q, b| {
                    Ok(is_number(&q, x) || self.hid(who, i, x, q, b)?)
                })
            }
            Terminal::Jmp(j, ys) => {
                let Some(s) = holder(&p, x) else {
                    return Ok(false);
                };
                // (what the block's variable `y` holds: `Own.landed`)
                let ps = self.c.block(*j)?.params;
                let landed = |y: VarId| match ps.iter().rposition(|q| q.x == y) {
                    Some(k) => ys.get(k).and_then(arg_var),
                    None => Some(y),
                };
                let holds = |y: &VarId| landed(*y).is_some_and(|z| is_it(&p, s, z));
                if let Some(y) = who.at.get(j) {
                    return Ok(holds(y));
                }
                let mut names = ps.iter().map(|q| q.x).chain([x]);
                let Some(y) = names.find(holds) else {
                    return Ok(false);
                };
                who.at.insert(*j, y);
                who.todo.push(*j);
                Ok(true)
            }
        }
    }

    /// Whether `f` says yes to each alternative of a `case` on `x` that's entered from `p`, in its state.
    fn each_way(
        &self,
        p: &St,
        x: VarId,
        alts: &[Alt],
        f: &mut dyn FnMut(St, &FnBody) -> Res<bool>,
    ) -> Res<bool> {
        let w = p.var(x)?;
        let names: Vec<u32> = alts
            .iter()
            .filter_map(|a| match a {
                Alt::Ctor(c, _) => Some(c.cidx),
                Alt::Default(_) => None,
            })
            .collect();
        for a in alts {
            if let Some(q) = self.c.enter(p.clone(), x, w, &names, a)?
                && !f(q, alt_body(a))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether nobody reads field `t.i` of the object of `s` from behind the place on (`Own.hidden`), and who holds it at each join point that it comes to: there it has to be
    /// so in each state in which that variable holds an object.
    fn hidden(&self, s: &Site, t: &Take) -> Res<(bool, Holders)> {
        let mut who = Who {
            at: FxMap::from_iter([(s.j, s.x)]),
            todo: vec![s.j],
        };
        let mut is = true;
        while let Some(j) = who.todo.pop() {
            let x = who.at[&j];
            for (_, q) in self.cert.0.iter().filter(|(k, _)| *k == j) {
                let q = q.state();
                is &= is_number(&q, x) || self.hid(&mut who, t.i, x, q, self.c.block(j)?.body)?;
            }
        }
        let mut who: Holders = who.at.into_iter().collect();
        who.sort_unstable();
        Ok((is, who))
    }

    /// Whether, before a place, each `y` is what's in the field of `x` (`Own.ready`).
    fn ready(p: &St, s: &Site) -> bool {
        let Some(Val::Ref(o)) = p.env.get(&s.x) else {
            return false;
        };
        let is = |t: &Take| match (p.env.get(&t.y), p.objs[*o].slot(t.i)) {
            (Some(Val::Ref(r)), Some(Val::Ref(q))) => *r == q,
            _ => false,
        };
        p.alive(*o) && !s.takes.is_empty() && s.takes.iter().all(is)
    }

    /// Whether, behind a place, the function holds `x` whole and knows nothing of those fields, and each `y` is there and whole (`Own.wholeThere`).
    fn settled(q: &St, s: &Site) -> bool {
        let Some(o) = holder(q, s.x) else {
            return false;
        };
        let whole = |t: &Take| {
            q.objs[o].slot(t.i).is_none()
                && other(q, o, t.y)
                && !matches!(q.env.get(&t.y), Some(Val::Ref(r)) if q.objs[*r].opened)
        };
        !q.objs[o].opened && s.takes.iter().all(whole)
    }

    /// Whether each place on the way through `b` from `p` is ready (`Own.spotsB`).
    fn spots(&self, mut p: St, b: &FnBody) -> Res<bool> {
        for i in &b.instrs {
            if let Instr::Jdecl(j, ..) = i
                && let Some(s) = self.sites.get(j)
                && !Self::ready(&p, s)
            {
                return Ok(false);
            }
            self.c.step(&mut p, i)?;
        }
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                self.each_way(&p, *x, alts, &mut |q, b| self.spots(q, b))
            }
            _ => Ok(true),
        }
    }

    /// Whether nobody reads the fields taken at a place again, and its join point is entered as it has to be (`Own.siteOk`). `found`: who holds the object where, for
    /// each field.
    fn site_ok(&self, s: &Site, found: &mut Vec<Holders>) -> Res<bool> {
        let mut fields = FxSet::default();
        let mut is = s.takes.iter().all(|t| fields.insert(t.i));
        for t in &s.takes {
            let (hidden, who) = self.hidden(s, t)?;
            is &= hidden;
            found.push(who);
        }
        let mut here = self.cert.0.iter().filter(|(j, _)| *j == s.j);
        Ok(is && here.all(|(_, q)| Self::settled(&q.state(), s)))
    }

    /// Whether the new code is the old but for the places (`Own.tookB`); `is`: what's left of the old instructions.
    fn took(
        &self,
        flags: &FxSet<VarId>,
        new: &FnBody,
        mut is: &[Instr],
        t: &Terminal,
        told: &mut dyn FnMut(&FnBody),
    ) -> bool {
        for (at, i) in new.instrs.iter().enumerate() {
            match i {
                Instr::Jdecl(j, ps, b) if let Some(s) = self.sites.get(j) => {
                    let counts = s.takes.len();
                    return ps.is_empty()
                        && is.len() >= counts
                        && Self::counts(s, &is[..counts])
                        && Self::asks(s, flags, &is[..counts], &new.instrs[at + 1..], &new.term)
                        && self.took(flags, b, &is[counts..], t, told);
                }
                Instr::Jdecl(j, ps, b) => {
                    let Some((Instr::Jdecl(j0, ps0, b0), rest)) = is.split_first() else {
                        return false;
                    };
                    told(b0);
                    if (j, ps) != (j0, ps0) || !self.took(flags, b, &b0.instrs, &b0.term, told) {
                        return false;
                    }
                    is = rest;
                }
                i => {
                    let Some((i0, rest)) = is.split_first() else {
                        return false;
                    };
                    if i != i0 {
                        return false;
                    }
                    is = rest;
                }
            }
        }
        if !is.is_empty() {
            return false;
        }
        match (&new.term, t) {
            (
                Terminal::Case { tid, x, x_ty, alts },
                Terminal::Case {
                    tid: tid0,
                    x: x0,
                    x_ty: ty0,
                    alts: a0,
                },
            ) => {
                // (of what type it is, and what becomes of a value that no alternative names: the proof's code doesn't say)
                (tid, x, x_ty) == (tid0, x0, ty0)
                    && alts.len() == a0.len()
                    && alts.iter().zip(a0).all(|(a, a0)| {
                        let same = match (a, a0) {
                            (Alt::Ctor(c, _), Alt::Ctor(c0, _)) => c == c0,
                            (Alt::Default(_), Alt::Default(_)) => true,
                            _ => false,
                        };
                        let b0 = alt_body(a0);
                        same && self.took(flags, alt_body(a), &b0.instrs, &b0.term, told)
                    })
            }
            (Terminal::Jmp(j, ..), t0) => new.term == *t0 && !self.sites.contains_key(j),
            (t, t0) => t == t0,
        }
    }

    /// `is` count what a place takes, one after the other (`Own.counts`).
    fn counts(s: &Site, is: &[Instr]) -> bool {
        let counts = |(i, t): (&Instr, &Take)| matches!(i, Instr::Inc { x, n: 1, .. } if *x == t.y);
        is.len() == s.takes.len() && is.iter().zip(&s.takes).all(counts)
    }

    /// What a place asks and does, behind its join point (`Own.asksWho`): `let f := isShared x; case f of | 0 → set x i ◾; jmp j | 1 → inc y; jmp j`, with the old code's
    /// own `counts`.
    fn asks(s: &Site, flags: &FxSet<VarId>, counts: &[Instr], is: &[Instr], t: &Terminal) -> bool {
        let [Instr::Vdecl(f, _, Expr::IsShared(x))] = is else {
            return false;
        };
        let Terminal::Case {
            tid, x: f0, alts, ..
        } = t
        else {
            return false;
        };
        let [Alt::Ctor(alone, a), Alt::Ctor(shared, b)] = &alts[..] else {
            return false;
        };
        let back =
            |b: &FnBody| matches!(&b.term, Terminal::Jmp(j, ys) if *j == s.j && ys.is_empty());
        let clears = |(i, t): (&Instr, &Take)| matches!(i, Instr::Set(x, i, Arg::Erased) if (*x, *i) == (s.x, t.i));
        *tid == answer()
            && f == f0
            && flags.contains(f)
            && !flags.contains(&s.x)
            && *x == s.x
            && !alone.is_ref()
            && !shared.is_ref()
            && (alone.cidx, shared.cidx) == (0, 1)
            && back(a)
            && back(b)
            && a.instrs.len() == s.takes.len()
            && a.instrs.iter().zip(&s.takes).all(clears)
            && b.instrs == counts
    }
}

/// The variables of `b` that hold a field which is released at once: those that [`clean`] can hold of. The release has to ask whether that's an object: the field
/// of a place holds a number from there on, and the generator tells the two apart only where the code says so (the proof's code has no such word).
fn released(b: &FnBody, out: &mut FxSet<VarId>) {
    for (k, i) in b.instrs.iter().enumerate() {
        match i {
            Instr::Vdecl(z, _, Expr::Proj(..)) if matches!(b.instrs.get(k + 1), Some(Instr::Dec { x, n: 1, check: true, .. }) if x == z) =>
            {
                out.insert(*z);
            }
            Instr::Jdecl(_, _, b) => released(b, out),
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| released(alt_body(a), out));
    }
}

/// What the first check's refusals begin with here.
const FIRST: &str = "by the first check: ";

/// Whether `new` counts its references right, and does what `old` does but for the places `sites`, where it takes fields out (`Own.takesOk`); or why not. And what
/// that goes by.
pub fn taken(old: &Decl, new: &Decl, sites: &[Site], sigs: &Sigs) -> (Res<()>, Found) {
    let mut found = Found {
        sites: sites.iter().map(|s| (s.clone(), Vec::new())).collect(),
        ..Found::default()
    };
    let said = taken_by(old, new, sites, sigs, &mut found);
    (said, found)
}

fn taken_by(old: &Decl, new: &Decl, sites: &[Site], sigs: &Sigs, found: &mut Found) -> Res<()> {
    let none = FxSet::default();
    let mut c = Checker::new(new, &none, sigs, Second::Are(&none))?;
    c.sites = sites;
    let (Decl::Fdecl { body: old, .. }, body) = (old, c.body) else {
        return Err("no code".into());
    };
    let (mut z, mut flags) = (FxSet::default(), FxSet::default());
    released(body, &mut z);
    let at: FxMap<JoinPointId, &Site> = sites.iter().map(|s| (s.j, s)).collect();
    flag(body, &at, &mut flags);
    let sorted = |xs: &FxSet<VarId>| {
        let mut xs: Vec<VarId> = xs.iter().copied().collect();
        xs.sort_unstable();
        xs
    };
    (found.released, found.flags) = (sorted(&z), sorted(&flags));
    // (what this check goes by first: whether the code is right by itself)
    let cert = certified(&c, new, sigs).map_err(|e| format!("{FIRST}{e}"))?;
    let t = Taken {
        c,
        cert,
        sites: at,
        released: z,
    };
    let is = t.takes_ok(old, new, sites, &flags, sigs, &mut found.sites);
    found.cert = Some(t.cert);
    is
}

impl Taken<'_> {
    /// What `Own.takesOk` asks.
    fn takes_ok(
        &self,
        old: &FnBody,
        new: &Decl,
        sites: &[Site],
        flags: &FxSet<VarId>,
        sigs: &Sigs,
        found: &mut [(Site, Vec<Holders>)],
    ) -> Res<()> {
        // (of each place, whatever the answer to another question is: the proved check wants to know who holds the object where)
        let mut again = None;
        for (s, (_, who)) in sites.iter().zip(found) {
            if !self.site_ok(s, who)? && again.is_none() {
                again = Some(format!("a field of x_{} may be read again", s.x));
            }
        }
        let body = self.c.body;
        let mut unread = clean(flags, old);
        let same = self.took(flags, body, &old.instrs, &old.term, &mut |b| {
            unread &= clean(flags, b);
        });
        if !same {
            return Err("other code than before".into());
        }
        if !unread {
            return Err("the old code reads an answer of the new".into());
        }
        if !self.c.blocks.iter().all(|b| clean(&self.released, b.body)) {
            return Err("what a field held is read again".into());
        }
        if let Some(why) = again {
            return Err(why);
        }
        let mut ready = self.spots(first(&self.c, new, sigs), body)?;
        for (j, q) in &self.cert.0 {
            ready &= self.spots(q.state(), self.c.block(*j)?.body)?;
        }
        match ready {
            true => Ok(()),
            false => Err("a place takes something else than it counts".into()),
        }
    }
}

/// The answers of the places in `b`.
fn flag(b: &FnBody, sites: &FxMap<JoinPointId, &Site>, out: &mut FxSet<VarId>) {
    for (k, i) in b.instrs.iter().enumerate() {
        if let Instr::Jdecl(j, _, b0) = i {
            if sites.contains_key(j)
                && let Some(Instr::Vdecl(f, ..)) = b.instrs.get(k + 1)
            {
                out.insert(*f);
            }
            flag(b0, sites, out);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| flag(alt_body(a), sites, out));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opt::own::Sig;
    use crate::opt::take::take;
    use crate::types::{CtorInfo, DeclInfo, IrType, Param};
    use IrType::{Object, TObject, UInt8};

    fn param(x: VarId, borrow: bool) -> Param {
        let ty = Object;
        Param { x, borrow, ty }
    }

    fn put(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, Object, e)
    }

    /// `let x := T.f ys`: `T.keeps` and `T.gives` take what they're given, `T.looks` borrows it.
    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        let ys = ys.iter().map(|y| Arg::Var(*y)).collect();
        put(x, Expr::Fap(Name::from_dotted(f), ys))
    }

    fn count(x: VarId) -> Instr {
        let (n, check, persistent) = (1, true, false);
        Instr::Inc {
            x,
            n,
            check,
            persistent,
        }
    }

    fn release(x: VarId) -> Instr {
        let (n, check, persistent) = (1, true, false);
        Instr::Dec {
            x,
            n,
            check,
            persistent,
        }
    }

    fn sigs(f: &Name) -> Option<Sig> {
        let f = f.to_string();
        let (params, ret) = match f.as_str() {
            "T.looks" => (vec![param(1, true)], Object),
            "T.f" => (vec![param(1, false), param(9, true)], Object),
            "T.lent" => (vec![param(1, true), param(9, true)], Object),
            _ => (vec![param(1, false)], Object),
        };
        Some(Sig {
            params,
            untouched: Vec::new(),
            c: false,
            ret,
            held: Vec::new(),
            held_ret: false,
            element: None,
            on_array: None,
            counted: false,
        })
    }

    /// `T.f x_1 @&x_9 := …`, or `T.lent @&x_1 @&x_9 := …`.
    fn function(name: &str, instrs: Vec<Instr>, term: Terminal) -> Decl {
        let name = Name::from_dotted(name);
        Decl::Fdecl {
            params: sigs(&name).expect("one of these").params,
            name,
            ty: Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        }
    }

    /// What Lean's compiler makes of `let t := T.keeps s.0; …; t`, with `then` in the place of the dots: the field is counted for the call, since `s` holds it still.
    fn counted(name: &str, then: Vec<Instr>) -> Decl {
        let mut instrs = vec![put(2, Expr::Proj(0, 1)), count(2), call(3, "T.keeps", &[2])];
        instrs.extend(then);
        function(name, instrs, Terminal::Ret(Arg::Var(3)))
    }

    /// What the pass makes of it, and where.
    fn made(old: &Decl) -> Option<(Decl, Vec<Site>)> {
        take(old, &sigs, &|_| true).map(|(new, places)| (new, places.sites))
    }

    fn says(old: &Decl, new: &Decl, sites: &[Site]) -> Res<()> {
        taken(old, new, sites, &sigs).0
    }

    fn body(d: &mut Decl) -> &mut FnBody {
        match d {
            Decl::Fdecl { body, .. } => body,
            Decl::Extern { .. } => unreachable!(),
        }
    }

    /// spec 048 FR22: a field that's read no more is taken out for a call that takes it, where the object's other fields are read behind it, and a release of what's in it
    /// is no read.
    #[test]
    fn a_field_that_is_read_no_more_is_taken_out() {
        let other = || put(4, Expr::Proj(1, 1));
        let looks = || call(5, "T.looks", &[4]);
        let ends = || vec![release(5), release(1)];
        let old = counted("T.f", [vec![other(), looks()], ends()].concat());
        let (new, sites) = made(&old).expect("a place");
        assert_eq!(says(&old, &new, &sites), Ok(()));
        let [site] = &sites[..] else {
            panic!("{sites:?}");
        };
        assert_eq!((site.x, site.takes.len()), (1, 1));
        assert_eq!((site.takes[0].y, site.takes[0].i), (2, 0));
        // where the object's cell is freed by hand, its fields go first
        let mut old = counted("T.f", vec![other(), looks(), release(5)]);
        body(&mut old)
            .instrs
            .push(Instr::Vdecl(8, UInt8, Expr::IsShared(1)));
        let fields = [put(6, Expr::Proj(0, 1)), release(6), release(4)];
        let mut term = asked(
            0,
            [&fields[..], &[Instr::Del(1)]].concat(),
            vec![release(1)],
        );
        if let Terminal::Case { alts, .. } = &mut term {
            alts.iter_mut()
                .for_each(|a| a.body_mut().term = Terminal::Ret(Arg::Var(3)));
        }
        body(&mut old).term = term;
        let (new, sites) = made(&old).expect("a place");
        assert_eq!(says(&old, &new, &sites), Ok(()));
        // (but not where the release takes what's in the field for an object)
        for d in [&mut old.clone(), &mut new.clone()] {
            unasked(body(d));
            let is_old = d.to_string().lines().count() == old.to_string().lines().count();
            let (o, n) = if is_old { (&*d, &new) } else { (&old, &*d) };
            assert!(says(o, n, &sites).is_err(), "{d}");
        }
        let (mut o, mut n) = (old.clone(), new.clone());
        unasked(body(&mut o));
        unasked(body(&mut n));
        let said = says(&o, &n, &sites).unwrap_err();
        assert!(said.contains("may be read again"), "{said}");
    }

    /// Each release of `x_6` without the question whether that's an object.
    fn unasked(b: &mut FnBody) {
        for i in &mut b.instrs {
            match i {
                Instr::Dec { x: 6, check, .. } => *check = false,
                Instr::Jdecl(_, _, b) => unasked(b),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &mut b.term {
            alts.iter_mut().for_each(|a| unasked(a.body_mut()));
        }
    }

    /// Each reason not to take the field out: the object is somebody else's, the field is read again, by the function or by one that it's given to, the object is counted, kept
    /// or returned, or the field's value is read when it has been given away. The pass doesn't propose it, and the check refuses it.
    #[test]
    fn a_field_that_somebody_may_read_stays() {
        let look = |x| [call(5, "T.looks", &[x]), release(5)];
        let cases: Vec<(&str, &str, Vec<Instr>, Terminal)> = vec![
            ("lent", "T.lent", look(1).into(), Terminal::Ret(Arg::Var(3))),
            (
                "read again",
                "T.f",
                [
                    vec![put(4, Expr::Proj(0, 1))],
                    look(4).into(),
                    vec![release(1)],
                ]
                .concat(),
                Terminal::Ret(Arg::Var(3)),
            ),
            (
                "given to one that looks",
                "T.f",
                [look(1).into(), vec![release(1)]].concat(),
                Terminal::Ret(Arg::Var(3)),
            ),
            (
                "counted",
                "T.f",
                vec![count(1), call(4, "T.keeps", &[1]), release(4), release(1)],
                Terminal::Ret(Arg::Var(3)),
            ),
            (
                "kept",
                "T.f",
                vec![call(4, "T.keeps", &[1]), release(4)],
                Terminal::Ret(Arg::Var(3)),
            ),
            (
                "returned",
                "T.f",
                vec![release(3)],
                Terminal::Ret(Arg::Var(1)),
            ),
        ];
        for (what, name, then, term) in cases {
            let mut old = counted(name, then);
            body(&mut old).term = term;
            assert!(made(&old).is_none(), "{what}: {old}");
            // (as if the pass had said so)
            let mut new = old.clone();
            let b = body(&mut new);
            let rest = b.instrs.split_off(2);
            b.instrs.pop();
            let term = b.term.clone();
            let instrs = rest;
            b.instrs
                .push(Instr::Jdecl(7, Vec::new(), FnBody { instrs, term }));
            b.instrs.push(Instr::Vdecl(8, UInt8, Expr::IsShared(1)));
            b.term = asked(7, vec![Instr::Set(1, 0, Arg::Erased)], vec![count(2)]);
            let said = says(&old, &new, &[a_site()]);
            assert!(said.is_err(), "{what}: {new}");
        }
        // what was in it, read when it has been given away
        let old = counted("T.f", [look(2).into(), vec![release(1)]].concat());
        let (new, sites) = made(&old).expect("a place, for the check to refuse");
        let said = says(&old, &new, &sites).unwrap_err();
        assert!(said.contains("may have been freed"), "{said}");
    }

    fn a_site() -> Site {
        let takes = vec![Take { y: 2, i: 0 }];
        Site { j: 7, x: 1, takes }
    }

    /// `case x_8 of | false → alone; jmp j | true → shared; jmp j`.
    fn asked(j: JoinPointId, alone: Vec<Instr>, shared: Vec<Instr>) -> Terminal {
        let way = |name: &str, cidx, instrs| {
            let name = Name::from_dotted(name);
            let (size, usize, ssize) = (0, 0, 0);
            let term = Terminal::Jmp(j, Vec::new());
            Alt::Ctor(
                CtorInfo {
                    name,
                    cidx,
                    size,
                    usize,
                    ssize,
                },
                FnBody { instrs, term },
            )
        };
        Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x: 8,
            x_ty: UInt8,
            alts: vec![way("Bool.false", 0, alone), way("Bool.true", 1, shared)],
        }
    }

    /// Each mistake that a pass could make in a place, each for itself: another field than the counted one, or one twice; the two ways exchanged; another object asked, or
    /// none; a count left out or one too many; and a place that isn't told of. And one behind it: a `case` that says another type, or something else of a value that none of its
    /// alternatives names.
    #[test]
    fn a_place_that_does_something_else_is_refused() {
        let then = [
            put(4, Expr::Proj(1, 1)),
            call(5, "T.looks", &[4]),
            release(5),
            release(1),
        ];
        let old = counted("T.f", then.into());
        let clear = |i| Instr::Set(1, i, Arg::Erased);
        let with = |ask: Expr, alone: Vec<Instr>, shared: Vec<Instr>| {
            let mut new = old.clone();
            let b = body(&mut new);
            let instrs = b.instrs.split_off(2);
            b.instrs.pop();
            let term = b.term.clone();
            b.instrs
                .push(Instr::Jdecl(7, Vec::new(), FnBody { instrs, term }));
            b.instrs.push(Instr::Vdecl(8, UInt8, ask));
            b.term = asked(7, alone, shared);
            new
        };
        let right = with(Expr::IsShared(1), vec![clear(0)], vec![count(2)]);
        assert_eq!(says(&old, &right, &[a_site()]), Ok(()));
        let wrong = [
            with(Expr::IsShared(1), vec![clear(1)], vec![count(2)]),
            with(Expr::IsShared(1), vec![count(2)], vec![clear(0)]),
            with(Expr::IsShared(2), vec![clear(0)], vec![count(2)]),
            with(Expr::IsShared(1), vec![clear(0)], vec![]),
            with(Expr::IsShared(1), vec![], vec![count(2)]),
            with(Expr::IsShared(1), vec![clear(0), count(2)], vec![count(2)]),
            with(Expr::IsShared(1), vec![clear(0)], vec![count(2), count(2)]),
        ];
        for new in &wrong {
            assert!(says(&old, new, &[a_site()]).is_err(), "{new}");
        }
        let mut new = right.clone();
        if let Terminal::Case { tid, .. } = &mut body(&mut new).term {
            tid.last = true;
        }
        assert!(says(&old, &new, &[a_site()]).is_err(), "{new}");
        assert!(says(&old, &right, &[]).is_err());
        let mut twice = a_site();
        twice.takes.push(Take { y: 2, i: 0 });
        assert!(says(&old, &right, &[twice]).is_err());
        let ends = |last: bool, x_ty: IrType| {
            let ty = Name::from_dotted("T");
            let to = FnBody {
                instrs: Vec::new(),
                term: Terminal::Ret(Arg::Var(3)),
            };
            let mut old = old.clone();
            body(&mut old).term = Terminal::Case {
                tid: CaseOf { ty, last },
                x: 9,
                x_ty,
                alts: vec![Alt::Default(to)],
            };
            let (new, sites) = made(&old).expect("a place");
            (old, new, sites)
        };
        let (old, new, sites) = ends(false, Object);
        assert_eq!(says(&old, &new, &sites), Ok(()));
        for (_, other, sites) in [ends(true, Object), ends(false, TObject)] {
            let said = says(&old, &other, &sites);
            assert_eq!(said, Err("other code than before".into()), "{other}");
        }
    }
}
