//! spec 048 FR22: whether new code that takes a field out of an object which only the function holds does what the old code does, which counts what's in the field
//! once more; whether one does that empties a slot of an array which only the function holds, and which it writes before anybody reads it; and whether one does that asks how
//! long an array is before it gives that away, where the old code keeps it to ask behind the call:
//! `proofs/ir-ownership/Own/Taken.lean` and the checks of `Unread.lean`, `Slot.lean` and `Forget.lean`, function by function under their names. What's proved of a
//! program of such functions (`Own.taken_ok`): each call returns the same value.

use super::{
    Certificate, Checker, Entry, InFrame, Res, Second, Sig, Sigs, St, Val, alt_body, arg_var,
    certified, first, is_obj,
};
use crate::c_fn::{ArrayOp, CFn, NatOp};
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{
    Alt, Arg, CaseOf, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitVal, Nat, Param, Terminal,
    VarId,
};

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

/// A place in the new code where a slot of an array is emptied (`Own.Slot`), by the join point behind it: the array, by the name that it has before the place and by the one behind it, and
/// the variable that holds the index.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Slot {
    pub j: JoinPointId,
    pub g: VarId,
    pub e: VarId,
    pub k: VarId,
}

/// All places of a function's new code.
#[derive(Clone, Default, Debug)]
pub struct Placed {
    pub fields: Vec<Site>,
    pub slots: Vec<Slot>,
    /// The variables that hold a length which the new code asks for before a call, and the old one behind it.
    pub early: Vec<VarId>,
}

impl From<Vec<Site>> for Placed {
    fn from(fields: Vec<Site>) -> Placed {
        Placed {
            fields,
            ..Placed::default()
        }
    }
}

impl Placed {
    /// The one with that join point behind it.
    pub(super) fn behind(&self, j: JoinPointId) -> Option<Place<'_>> {
        let field = self.fields.iter().find(|s| s.j == j).map(Place::Fields);
        field.or_else(|| self.slots.iter().find(|s| s.j == j).map(Place::Slot))
    }
}

pub(super) enum Place<'a> {
    Fields(&'a Site),
    Slot(&'a Slot),
}

impl Place<'_> {
    /// The variable that holds the object behind it.
    fn holder(&self) -> VarId {
        match self {
            Place::Fields(s) => s.x,
            Place::Slot(s) => s.e,
        }
    }

    /// A state behind the place, its object whole again: so it's the same on both ways there. `None`: it is, or can't be.
    pub(super) fn whole(&self, p: &St) -> Option<St> {
        match p.env.get(&self.holder()) {
            Some(&Val::Ref(s)) if p.objs[s].opened => {
                let mut p = p.clone();
                p.close_v(Val::Ref(s)).ok()?;
                Some(p)
            }
            _ => None,
        }
    }

    /// What a way knows on which nothing was taken out, and the other one doesn't: what's in it, that the object keeps that alive, and who else holds the object.
    pub(super) fn forget(&self, q: &mut Entry) {
        let of = |q: &Entry, x: VarId| match q.env.iter().find(|(y, _)| *y == x) {
            Some((_, Val::Ref(s))) => Some(*s),
            _ => None,
        };
        let Some(o) = of(q, self.holder()).filter(|o| !q.objs[*o].opened) else {
            return;
        };
        q.objs[o].once = false;
        match self {
            Place::Fields(s) => {
                for t in &s.takes {
                    q.objs[o].slots.retain(|(i, _)| *i != t.i);
                    if let Some(r) = of(q, t.y) {
                        q.objs[r].lenders.retain(|l| *l != o);
                    }
                }
            }
            // (whichever of them was in the slot; and only two of the three ways have asked who holds the array)
            Place::Slot(_) => {
                q.objs[o].asked = false;
                for r in 0..q.objs.len() {
                    if q.objs[r].own > 0 && q.objs[r].lenders.contains(&o) {
                        q.objs[r].lenders.retain(|l| *l != o);
                    }
                }
            }
        }
    }
}

/// What a call gives a function declared as `sig`. For an erased parameter that is nothing: the function doesn't look at it (`Reading.lean`).
fn given<'a>(sig: &'a Sig, ys: &'a [Arg]) -> impl Iterator<Item = Arg> + Clone + use<'a> {
    let of = |(k, y): (usize, &Arg)| match sig.params.get(k).map(|p| &p.ty) {
        Some(IrType::Erased | IrType::Void) => Arg::Erased,
        _ => *y,
    };
    ys.iter().enumerate().map(of)
}

/// What a call `f ys` writes into which slot, if it's one of those that write an array's (`Own.Arrays.write`): the array, the variable that holds the index, and the value.
pub fn write(f: &Name, ys: &[Arg], sigs: &Sigs) -> Option<(VarId, VarId, Arg)> {
    if ys.len() < 4 {
        return None;
    }
    let sig = sigs(f)?;
    if !matches!(sig.c_fn, Some(CFn::Array(ArrayOp::Set | ArrayOp::FSet))) {
        return None;
    }
    match given(&sig, ys).collect::<Vec<_>>()[..] {
        [Arg::Erased, Arg::Var(g), Arg::Var(k), v, ref rest @ ..] => {
            let is = rest.iter().all(|y| *y == Arg::Erased);
            is.then_some((g, k, v))
        }
        _ => None,
    }
}

/// `let n := f ◾ … ◾ x`, with so many erased arguments: how long what `x` holds is (`Own.Length`; the proof's code doesn't say of which type of number that is).
#[derive(Clone, PartialEq, Eq)]
struct Length {
    x: VarId,
    n: VarId,
    ty: IrType,
    f: Name,
    erased: usize,
}

/// Where the two codes are apart, from a length on that the new code asks for early (`Own.Aside`).
#[derive(Clone, Default)]
struct Aside {
    /// What it has asked for before the call that comes next.
    early: Vec<Length>,
    /// The variables whose object a call was given in the new code, and that the old one holds on to.
    kept: Vec<VarId>,
    /// The lengths of these that the old code hasn't asked for yet.
    ahead: Vec<Length>,
    /// The variables that the old code has no more use for, or never binds on this way.
    gone: Vec<VarId>,
}

impl Aside {
    /// Whether no call is between the two codes (`Own.Aside.closed`).
    fn closed(&self) -> bool {
        self.early.is_empty() && self.kept.is_empty() && self.ahead.is_empty()
    }

    /// The variables that may hold something else in the new code than in the old one (`Own.Aside.off`).
    fn off(&self) -> impl Iterator<Item = VarId> {
        let lengths = self.early.iter().chain(&self.ahead).map(|l| l.n);
        lengths.chain(self.kept.iter().chain(&self.gone).copied())
    }

    fn has(&self, x: VarId) -> bool {
        self.off().any(|y| y == x)
    }
}

/// Of each join point, variables.
type There = Vec<(JoinPointId, Vec<VarId>)>;

/// Which of the variables `xs` nobody names from each join point of `b` on.
fn gone(b: &FnBody, xs: &[VarId]) -> There {
    // of each join point, which of them its code names, and where it jumps to
    let mut points: Vec<(JoinPointId, FxSet<VarId>, Vec<JoinPointId>)> = Vec::new();
    let mut todo = vec![b];
    while let Some(b) = todo.pop() {
        for i in &b.instrs {
            if let Instr::Jdecl(j, _, jb) = i {
                let (mut named, mut to, mut inner) = (FxSet::default(), Vec::new(), vec![jb]);
                while let Some(b) = inner.pop() {
                    let mut names = |x: VarId| _ = xs.contains(&x) && named.insert(x);
                    for i in &b.instrs {
                        i.uses(&mut names);
                        binds(i).into_iter().for_each(&mut names);
                    }
                    b.term.uses(&mut names);
                    if let Terminal::Jmp(j, _) = &b.term {
                        to.push(*j);
                    }
                    inner.extend(b.inner());
                }
                points.push((*j, named, to));
            }
        }
        todo.extend(b.inner());
    }
    loop {
        let mut more = false;
        for k in 0..points.len() {
            for j in points[k].2.clone() {
                let there: Vec<VarId> = match points.iter().find(|p| p.0 == j) {
                    Some(p) => p.1.iter().copied().collect(),
                    None => Vec::new(),
                };
                for x in there {
                    more |= points[k].1.insert(x);
                }
            }
        }
        if !more {
            break;
        }
    }
    let not = |named: &FxSet<VarId>| xs.iter().copied().filter(|x| !named.contains(x)).collect();
    points
        .iter()
        .map(|(j, named, _)| (*j, not(named)))
        .collect()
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
    /// The slots that are emptied, and of each the join points that one can come to before it's written.
    slots: Vec<(Slot, Vec<JoinPointId>)>,
    released: Vec<VarId>,
    flags: Vec<VarId>,
    /// Of each join point's code behind which places it is where slots were emptied (`Own.Marks.forced`).
    forced: Vec<(JoinPointId, Vec<JoinPointId>)>,
    /// The variables that hold a length which was asked for early, and those that the old code has no more use for at each join point (`Own.Marks.gone`).
    early: Vec<VarId>,
    gone: There,
    /// The functions that say how long an array is, compare numbers, and write a slot.
    arrays: [Vec<Name>; 3],
    /// Those that say how long an array, a string or the like is, each with those that take such a thing (`Own.Arrays.lens`).
    lengths: Vec<(Name, Vec<Name>)>,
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
            for (s, at) in &mut self.slots {
                let same = other.slots.iter().find(|(o, _)| o.j == s.j);
                *at = same.map(|(_, at)| at.clone()).unwrap_or_default();
            }
            self.forced.clone_from(&other.forced);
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
        let numbers = |f: &mut std::fmt::Formatter<'_>, xs: &[u32]| {
            write!(f, " {}", xs.len())?;
            xs.iter().try_for_each(|x| write!(f, " {x}"))
        };
        write!(f, " {}", self.slots.len())?;
        for (s, at) in &self.slots {
            write!(f, " {} {} {} {}", s.j, s.g, s.e, s.k)?;
            numbers(f, at)?;
        }
        numbers(f, &self.early)?;
        numbers(f, &self.released)?;
        numbers(f, &self.flags)?;
        for there in [&self.forced, &self.gone] {
            write!(f, " {}", there.len())?;
            for (j, xs) in there {
                write!(f, " {j}")?;
                numbers(f, xs)?;
            }
        }
        let names = |f: &mut std::fmt::Formatter<'_>, names: &[Name]| {
            write!(f, " {}", names.len())?;
            names.iter().try_for_each(|n| write!(f, " {n}"))
        };
        self.arrays.iter().try_for_each(|a| names(f, a))?;
        write!(f, " {}", self.lengths.len())?;
        for (n, takes) in &self.lengths {
            write!(f, " {n}")?;
            names(f, takes)?;
        }
        match &self.cert {
            Some(c) => write!(f, " {c}"),
            None => write!(f, " 0"),
        }
    }
}

/// What an instruction does with an object whose field, or slot, nobody may read (`Own.hides`, `Own.hidesS`).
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
    sigs: &'a Sigs<'a>,
    sites: FxMap<JoinPointId, &'a Site>,
    slots: FxMap<JoinPointId, &'a Slot>,
    early: &'a [VarId],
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

/// The variable that `i` binds (`Own.Instr.binds`).
fn binds(i: &Instr) -> Option<VarId> {
    match i {
        Instr::Vdecl(z, ..) => Some(*z),
        _ => None,
    }
}

/// Whether the code reads none of the variables `z`, but for a release of one right behind its binding (`Own.cleanB`; that of its join points isn't looked at).
fn clean(z: &FxSet<VarId>, b: &FnBody) -> bool {
    clean_at(z, &b.instrs, &b.term)
}

/// The same of what's left of a body (`Own.cleanI`).
fn clean_at(z: &FxSet<VarId>, instrs: &[Instr], term: &Terminal) -> bool {
    let mut now = None;
    for i in instrs {
        let mut reads = false;
        one(i, &mut |y| reads |= z.contains(y));
        let releases = matches!(i, Instr::Dec { x, n: 1, .. } if now == Some(*x));
        if reads && !releases {
            return false;
        }
        now = binds(i);
    }
    let arg = |a: &Arg| arg_var(a).is_none_or(|y| !z.contains(&y));
    match term {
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
                    let sig = self.c.sig(f).ok()?;
                    let gave = q.give(&sig, ys);
                    let others = given(&sig, ys).all(|y| arg_var(&y).is_none_or(|y| other(&y)));
                    then(others && gave.is_ok() && q.objs[s].own > 0, Hidden)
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

    /// Whether everything that `ins` names is there and isn't `o`.
    fn others(&self, p: &St, o: usize, ins: &Instr) -> bool {
        if let Instr::Vdecl(_, _, Expr::Fap(f, ys)) = ins
            && let Ok(sig) = self.c.sig(f)
        {
            return given(&sig, ys)
                .filter_map(|y| arg_var(&y))
                .all(|y| other(p, o, y));
        }
        let mut others = true;
        one(ins, &mut |y| others &= other(p, o, *y));
        others
    }

    /// What instruction `ins`, in state `p`, does with array `o`, whose slot nobody may read (`Own.hidesS`); `None`: it may read it.
    fn hides_slot(&self, s: &Slot, p: &St, o: usize, ins: &Instr) -> Option<After> {
        if matches!(ins, Instr::Vdecl(z, ..) if *z == s.e || *z == s.k) {
            return None;
        }
        if let Instr::Vdecl(_, _, Expr::Fap(f, ys)) = ins
            && let Some((g, k, v)) = write(f, ys, self.sigs)
            && is_it(p, o, g)
        {
            let new = arg_var(&v).is_none_or(|v| other(p, o, v));
            return (k == s.k && new).then_some(After::Over);
        }
        // (which field it is doesn't matter to one that doesn't name the object)
        let hidden = self.others(p, o, ins) && self.hides(0, s.e, p, o, ins) == Some(After::Hidden);
        hidden.then_some(After::Hidden)
    }

    /// Whether `b`, from state `p`, never reads that slot before it's written (`Own.hidSB`). `at`: the join points that one comes to.
    fn hid_slot(&self, at: &mut Vec<JoinPointId>, s: &Slot, mut p: St, b: &FnBody) -> Res<bool> {
        for ins in &b.instrs {
            let Some(o) = holder(&p, s.e) else {
                return Ok(false);
            };
            match self.hides_slot(s, &p, o, ins) {
                Some(After::Hidden) => {
                    self.c.step(&mut p, ins)?;
                    if p.objs[o].own == 0 {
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
            Terminal::Case { x: y, alts, .. } => match holder(&p, s.e) {
                Some(o) if other(&p, o, *y) => {
                    self.each_way(&p, *y, alts, &mut |q, b| self.hid_slot(at, s, q, b))
                }
                _ => Ok(false),
            },
            Terminal::Jmp(j, _) => {
                let ps = self.c.block(*j)?.params;
                if holder(&p, s.e).is_none() || ps.iter().any(|q| q.x == s.e || q.x == s.k) {
                    return Ok(false);
                }
                if !at.contains(j) {
                    at.push(*j);
                }
                Ok(true)
            }
        }
    }

    /// Whether nobody reads the slot from behind the place on before it's written (`Own.hiddenS`), and the join points that one comes to before that.
    fn hidden_slot(&self, s: &Slot) -> Res<(bool, Vec<JoinPointId>)> {
        let (mut at, mut next, mut is) = (vec![s.j], 0, true);
        while let Some(j) = at.get(next).copied() {
            next += 1;
            for (_, q) in self.cert.0.iter().filter(|(k, _)| *k == j) {
                is &= self.hid_slot(&mut at, s, q.state(), self.c.block(j)?.body)?;
            }
        }
        Ok((is, at))
    }

    /// Whether, behind a place where a slot is emptied, the function holds the array whole and knows nothing of what's in it (`Own.wholeS`).
    fn settled_slot(q: &St, s: &Slot) -> bool {
        holder(q, s.e).is_some_and(|o| !q.objs[o].opened && q.objs[o].slots.is_empty())
    }

    /// Whether nobody reads the slot emptied at a place before it's written, and its join point is entered as it has to be (`Own.slotOk`). `found`: the join points in between.
    fn slot_ok(&self, s: &Slot, found: &mut Vec<JoinPointId>) -> Res<bool> {
        let (hidden, at) = self.hidden_slot(s)?;
        *found = at;
        let mut here = self.cert.0.iter().filter(|(j, _)| *j == s.j);
        Ok(hidden && here.all(|(_, q)| Self::settled_slot(&q.state(), s)))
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

    /// Whether none of `xs` is a name of an array whose slot was emptied at one of the places `behind` (`Own.apartFrom`).
    fn apart(&self, behind: &[JoinPointId], xs: impl IntoIterator<Item = VarId>) -> bool {
        let mut xs = xs.into_iter();
        xs.all(|x| {
            behind
                .iter()
                .all(|j| x != self.slots[j].g && x != self.slots[j].e)
        })
    }

    /// Whether `i` is the old code's `i0`, but for the new names that arrays have as arguments behind the places `behind` (`Own.eqN`).
    fn same(&self, behind: &[JoinPointId], i: &Instr, i0: &Instr) -> bool {
        if let (Instr::Vdecl(z, ty, Expr::Fap(f, ys)), Instr::Vdecl(z0, ty0, Expr::Fap(f0, ys0))) =
            (i, i0)
            && !behind.is_empty()
            && self.c.element_of(f, ys).is_none()
            && let Ok(sig) = self.c.sig(f)
        {
            let new = |y: Arg, y0: Arg| {
                let names = |s: &Slot| (Arg::Var(s.e), Arg::Var(s.g));
                behind.iter().any(|j| (y, y0) == names(self.slots[j]))
            };
            let mut both = given(&sig, ys).zip(given(&sig, ys0));
            return (z, ty, f, ys.len()) == (z0, ty0, f0, ys0.len())
                && both.all(|(y, y0)| y == y0 || new(y, y0));
        }
        i == i0
    }

    /// Which length `i` asks for, if it does (`Own.lengthOf`).
    fn length_of(&self, m: &Marks, i: &Instr) -> Option<Length> {
        let Instr::Vdecl(n, ty, Expr::Fap(f, ys)) = i else {
            return None;
        };
        m.lengths.iter().find(|(l, _)| l == f)?;
        let sig = self.c.sig(f).ok()?;
        let mut ys = given(&sig, ys).collect::<Vec<_>>();
        let Some(Arg::Var(x)) = ys.pop() else {
            return None;
        };
        let (n, ty, f, erased) = (*n, ty.clone(), f.clone(), ys.len());
        let is = ys.iter().all(|y| *y == Arg::Erased);
        is.then_some(Length {
            x,
            n,
            ty,
            f,
            erased,
        })
    }

    /// Whether `i` gives what `l` is asked of to a function that takes such a thing there, by its name (`Own.Arrays.wants`).
    fn wants(&self, m: &Marks, l: &Length, i: &Instr) -> bool {
        let Instr::Vdecl(_, _, Expr::Fap(f, ys)) = i else {
            return false;
        };
        let Ok(sig) = self.c.sig(f) else {
            return false;
        };
        let takes = m.lengths.iter().any(|(k, of)| *k == l.f && of.contains(f));
        takes && given(&sig, ys).find(|y| *y != Arg::Erased) == Some(Arg::Var(l.x))
    }

    /// Whether `i` names one of the variables that may hold something else in the new code (`Own.Instr.vars`).
    fn names_any(&self, s: &Aside, i: &Instr) -> bool {
        if let Instr::Vdecl(_, _, Expr::Fap(f, ys)) = i
            && let Ok(sig) = self.c.sig(f)
        {
            return given(&sig, ys).any(|y| arg_var(&y).is_some_and(|y| s.has(y)));
        }
        let mut any = false;
        one(i, &mut |y| any |= s.has(*y));
        any
    }

    /// Takes from `is` what only the old code has: it asks for lengths that the new code knows, and lets go of what the new code has given away (`Own.skips`).
    fn skips(&self, m: &Marks, s: &mut Aside, is: &mut &[Instr]) {
        while !s.kept.is_empty()
            && let Some((i, rest)) = is.split_first()
        {
            match i {
                Instr::Dec { x, n: 1, .. } if s.kept.contains(x) => {
                    s.kept.retain(|y| y != x);
                    let (its, others) = std::mem::take(&mut s.ahead)
                        .into_iter()
                        .partition::<Vec<_>, _>(|l| l.x == *x);
                    s.ahead = others;
                    s.gone.push(*x);
                    s.gone.extend(its.iter().map(|l| l.n));
                }
                i => match self.length_of(m, i) {
                    Some(l) if s.ahead.contains(&l) => s.ahead.retain(|k| *k != l),
                    _ => return,
                },
            }
            *is = rest;
        }
    }

    /// What's left of the old code behind the counterpart of the new code's `i`: the same instruction, or a count for the call that `i` is and the call (`Own.pair`).
    fn pair<'b>(
        &self,
        m: &Marks,
        s: &mut Aside,
        i: &Instr,
        is: &'b [Instr],
    ) -> Option<&'b [Instr]> {
        let same = |s: &Aside, i0: &Instr| {
            let apart = || !self.names_any(s, i0) && !binds(i).is_some_and(|z| s.has(z));
            self.same(&m.behind, i, i0) && self.apart(&m.behind, binds(i)) && apart()
        };
        let Some(x) = s.early.first().map(|l| l.x) else {
            let (i0, rest) = is.split_first()?;
            return same(s, i0).then_some(rest);
        };
        let [Instr::Inc { x: y, n: 1, .. }, c, rest @ ..] = is else {
            return None;
        };
        let takes = |l: &Length| l.x == x && self.wants(m, l, c);
        let is = same(s, c)
            && *y == x
            && binds(i) != Some(x)
            && !s.has(x)
            && self.apart(&m.behind, [x])
            && s.early.iter().all(takes);
        is.then(|| {
            s.kept.push(x);
            s.ahead.append(&mut s.early);
            rest
        })
    }

    /// Whether the new code is the old but for the places (`Own.tookB`); `is`: what's left of the old instructions.
    fn took(
        &self,
        m: &mut Marks,
        mut s: Aside,
        new: &FnBody,
        mut is: &[Instr],
        t: &Terminal,
    ) -> bool {
        self.skips(m, &mut s, &mut is);
        for (at, i) in new.instrs.iter().enumerate() {
            match i {
                Instr::Jdecl(j, ps, b) if let Some(p) = self.sites.get(j) => {
                    let counts = p.takes.len();
                    let asks = &new.instrs[at + 1..];
                    let named = |x: VarId| s.has(x);
                    return ps.is_empty()
                        && is.len() >= counts
                        && Self::counts(p, &is[..counts])
                        && Self::asks(p, &m.flags, &is[..counts], asks, &new.term)
                        && self.apart(&m.behind, asks.iter().filter_map(binds))
                        && s.closed()
                        && !named(p.x)
                        && !p.takes.iter().any(|t| named(t.y))
                        && self.took(m, s, b, &is[counts..], t);
                }
                Instr::Jdecl(j, ps, b) if let Some(p) = self.slots.get(j) => {
                    let array = |q: &Param| (q.x, q.borrow, is_obj(&q.ty)) == (p.e, false, true);
                    let asks = matches!(&ps[..], [q] if array(q))
                        && self.asks_room(p, m, &new.instrs[at + 1..], &new.term)
                        && clean_at(&m.flags, is, t)
                        && s.closed()
                        && !s.has(p.g)
                        && !s.has(p.k);
                    m.behind.push(*j);
                    let is = asks && self.took(m, s, b, is, t);
                    m.behind.pop();
                    return is;
                }
                Instr::Jdecl(j, ps, b) => {
                    let Some((Instr::Jdecl(j0, ps0, b0), rest)) = is.split_first() else {
                        return false;
                    };
                    m.unread &= clean(&m.flags, b0);
                    m.enter(*j);
                    if (j, ps) != (j0, ps0)
                        || !s.early.is_empty()
                        || !self.apart(&m.behind, ps.iter().map(|p| p.x))
                        || !self.took(m, m.aside(*j), b, &b0.instrs, &b0.term)
                    {
                        return false;
                    }
                    is = rest;
                    self.skips(m, &mut s, &mut is);
                }
                i if let Some(l) = self.length_of(m, i)
                    && self.early.contains(&l.n) =>
                {
                    let counts = |i: &Instr| matches!(i, Instr::Inc { x, n: 1, .. } if *x == l.x);
                    let asks = is.first().is_some_and(counts)
                        && s.early.iter().all(|k| k.x == l.x)
                        && !s.has(l.x)
                        && !s.has(l.n)
                        && l.n != l.x
                        && self.apart(&m.behind, [l.n]);
                    if !asks {
                        return false;
                    }
                    s.early.push(l);
                }
                i => {
                    let Some(rest) = self.pair(m, &mut s, i, is) else {
                        return false;
                    };
                    is = rest;
                    self.skips(m, &mut s, &mut is);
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
                    && !s.has(*x)
                    && alts.len() == a0.len()
                    && alts.iter().zip(a0).all(|(a, a0)| {
                        let same = match (a, a0) {
                            (Alt::Ctor(c, _), Alt::Ctor(c0, _)) => c == c0,
                            (Alt::Default(_), Alt::Default(_)) => true,
                            _ => false,
                        };
                        let b0 = alt_body(a0);
                        same && self.took(m, s.clone(), alt_body(a), &b0.instrs, &b0.term)
                    })
            }
            (Terminal::Jmp(j, ys), t0) => {
                let there = m.forced.iter().find(|(k, _)| k == j);
                let gone = m.aside(*j).gone;
                new.term == *t0
                    && !self.sites.contains_key(j)
                    && !self.slots.contains_key(j)
                    && there.is_none_or(|(_, b)| b.iter().all(|j| m.behind.contains(j)))
                    && !ys.iter().filter_map(arg_var).any(|y| s.has(y))
                    && s.off().all(|x| gone.contains(&x))
                    && s.kept.is_empty()
            }
            (Terminal::Ret(y), t0) => {
                new.term == *t0 && arg_var(y).is_none_or(|y| !s.has(y)) && s.kept.is_empty()
            }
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
        let Some([a, b]) = ways(t, *f) else {
            return false;
        };
        let back =
            |b: &FnBody| matches!(&b.term, Terminal::Jmp(j, ys) if *j == s.j && ys.is_empty());
        let clears = |(i, t): (&Instr, &Take)| matches!(i, Instr::Set(x, i, Arg::Erased) if (*x, *i) == (s.x, t.i));
        flags.contains(f)
            && !flags.contains(&s.x)
            && *x == s.x
            && back(a)
            && back(b)
            && a.instrs.len() == s.takes.len()
            && a.instrs.iter().zip(&s.takes).all(clears)
            && b.instrs == counts
    }

    /// What a place asks and does where a slot is emptied, behind its join point (`Own.asksRoom`): `let f := isShared g; case f of | 0 → let n := size g; let c := less k n; case c of
    /// | 0 → jmp j g | 1 → let z := 0; let h := set g k z; jmp j h | 1 → jmp j g`.
    fn asks_room(&self, s: &Slot, m: &Marks, is: &[Instr], t: &Terminal) -> bool {
        let [Instr::Vdecl(f, _, Expr::IsShared(g))] = is else {
            return false;
        };
        let Some([alone, shared]) = ways(t, *f) else {
            return false;
        };
        let [
            Instr::Vdecl(n, _, Expr::Fap(size, of)),
            Instr::Vdecl(c, _, Expr::Fap(less, than)),
        ] = &alone.instrs[..]
        else {
            return false;
        };
        let Some([past, within]) = ways(&alone.term, *c) else {
            return false;
        };
        let zero = Expr::Lit(LitVal::Num(Nat::Small(0)), Default::default());
        let [
            Instr::Vdecl(z, _, it),
            Instr::Vdecl(h, h_ty, Expr::Fap(set, ys)),
        ] = &within.instrs[..]
        else {
            return false;
        };
        let to = |b: &FnBody, x: VarId| b.term == Terminal::Jmp(s.j, vec![Arg::Var(x)]);
        let calls = |f: &Name, op: CFn, ys: &[Arg], these: &[Arg]| {
            let sig = (self.sigs)(f).filter(|s| s.c_fn == Some(op));
            sig.is_some_and(|sig| given(&sig, ys).eq(these.iter().copied()))
        };
        let new = [*f, *n, *c, *z, *h, s.e];
        *g == s.g
            && new.iter().all(|x| m.flags.contains(x))
            && !m.flags.contains(&s.g)
            && !m.flags.contains(&s.k)
            && self.apart(&m.behind, new)
            && calls(
                size,
                CFn::Array(ArrayOp::GetSize),
                of,
                &[Arg::Erased, Arg::Var(s.g)],
            )
            && calls(
                less,
                CFn::Nat(NatOp::DecLt),
                than,
                &[Arg::Var(s.k), Arg::Var(*n)],
            )
            && *it == zero
            && is_obj(h_ty)
            && write(set, ys, self.sigs) == Some((s.g, s.k, Arg::Var(*z)))
            && past.instrs.is_empty()
            && shared.instrs.is_empty()
            && to(past, s.g)
            && to(shared, s.g)
            && to(within, *h)
    }
}

impl Taken<'_> {
    /// Whether these functions are declared to take objects where they're given an array, or an index, and take the array over that they write (`Own.arraysOk`).
    fn arrays_ok(
        &self,
        [size, less, sets]: &[Vec<Name>; 3],
        lengths: &[(Name, Vec<Name>)],
    ) -> bool {
        let all = |fs: &[Name], is: &dyn Fn(&[Param]) -> bool| {
            (fs.iter()).all(|f| self.c.sig(f).is_ok_and(|s| is(&s.params)))
        };
        let obj = |p: &Param| is_obj(&p.ty);
        all(size, &|ps| matches!(ps, [_, a] if obj(a)))
            && all(less, &|ps| matches!(ps, [k, _] if obj(k)))
            && all(
                sets,
                &|ps| matches!(ps, [_, a, k, ..] if obj(a) && !a.borrow && obj(k)),
            )
            && lengths.iter().all(|(f, _)| {
                let of = |s: &Sig| s.params.last().is_some_and(obj) && !s.held.contains(&true);
                self.c.sig(f).is_ok_and(|s| of(&s))
            })
    }
}

/// The two ways of `case x of | false → … | true → …`.
fn ways(t: &Terminal, x: VarId) -> Option<[&FnBody; 2]> {
    let Terminal::Case {
        tid, x: y, alts, ..
    } = t
    else {
        return None;
    };
    let [Alt::Ctor(no, a), Alt::Ctor(yes, b)] = &alts[..] else {
        return None;
    };
    let is = *tid == answer() && *y == x && !no.is_ref() && !yes.is_ref();
    (is && (no.cidx, yes.cidx) == (0, 1)).then_some([a, b])
}

/// What [`Taken::took`] goes by on its way (`Own.Marks`).
struct Marks {
    /// The variables that only the new code has: the answers of its places, and what those that empty slots bind.
    flags: FxSet<VarId>,
    /// The places that the way is behind at which slots were emptied: their arrays have new names.
    behind: Vec<JoinPointId>,
    /// The same of each join point's code, the last place first.
    forced: Vec<(JoinPointId, Vec<JoinPointId>)>,
    /// Whether the old code's join points read none of the `flags`.
    unread: bool,
    /// [`Found::gone`] and [`Found::lengths`].
    gone: There,
    lengths: Vec<(Name, Vec<Name>)>,
}

impl Marks {
    /// The code of `j`, which is none of the places', comes next.
    fn enter(&mut self, j: JoinPointId) {
        let behind = self.behind.iter().rev().copied().collect();
        self.forced.push((j, behind));
    }

    /// What's so where join point `j`'s code begins (`Own.Marks.aside`).
    fn aside(&self, j: JoinPointId) -> Aside {
        let there = self.gone.iter().find(|(k, _)| *k == j);
        Aside {
            gone: there.map(|(_, xs)| xs.clone()).unwrap_or_default(),
            ..Aside::default()
        }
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

/// Whether `new` counts its references right, and does what `old` does but for these places, where it takes fields out, empties slots and asks for lengths early (`Own.takesOk`);
/// or why not. And what that goes by.
pub fn taken(old: &Decl, new: &Decl, places: &Placed, sigs: &Sigs) -> (Res<()>, Found) {
    let field = |s: &Site| (s.clone(), Vec::new());
    let slot = |s: &Slot| (*s, Vec::new());
    let mut found = Found {
        sites: places.fields.iter().map(field).collect(),
        slots: places.slots.iter().map(slot).collect(),
        early: places.early.clone(),
        ..Found::default()
    };
    let said = taken_by(old, new, places, sigs, &mut found);
    (said, found)
}

fn taken_by(old: &Decl, new: &Decl, places: &Placed, sigs: &Sigs, found: &mut Found) -> Res<()> {
    let (frame, none) = (InFrame::default(), FxSet::default());
    let mut c = Checker::new(new, &frame, sigs, Second::Are(&none))?;
    c.placed = Some(places);
    let (Decl::Fdecl { body: old, .. }, body) = (old, c.body) else {
        return Err("no code".into());
    };
    let (mut z, mut flags) = (FxSet::default(), FxSet::default());
    released(body, &mut z);
    flag(body, places, &mut flags);
    let sorted = |xs: &FxSet<VarId>| {
        let mut xs: Vec<VarId> = xs.iter().copied().collect();
        xs.sort_unstable();
        xs
    };
    (found.released, found.flags) = (sorted(&z), sorted(&flags));
    if !places.slots.is_empty() {
        found.arrays = arrays(body, sigs);
    }
    if !places.early.is_empty() {
        found.lengths = lengths(body, sigs);
        let mut asked = FxSet::from_iter(places.early.iter().copied());
        asked_of(body, &places.early, &mut asked);
        found.gone = gone(old, &sorted(&asked));
        found.gone.retain(|(_, xs)| !xs.is_empty());
    }
    // (what this check goes by first: whether the code is right by itself)
    let cert = certified(&c, new, sigs).map_err(|e| format!("{FIRST}{e}"))?;
    let t = Taken {
        c,
        cert,
        sigs,
        sites: places.fields.iter().map(|s| (s.j, s)).collect(),
        slots: places.slots.iter().map(|s| (s.j, s)).collect(),
        early: &places.early,
        released: z,
    };
    let is = t.takes_ok(old, new, flags, found);
    found.cert = Some(t.cert);
    is
}

/// The variables that `b` asks for a length of which `early` hold.
fn asked_of(b: &FnBody, early: &[VarId], out: &mut FxSet<VarId>) {
    for i in &b.instrs {
        if let Instr::Vdecl(n, _, Expr::Fap(_, ys)) = i
            && early.contains(n)
        {
            out.extend(ys.last().and_then(arg_var));
        }
    }
    b.inner().for_each(|b| asked_of(b, early, out));
}

/// The C functions that `b` calls.
fn c_functions(b: &FnBody, sigs: &Sigs) -> Vec<(Name, CFn)> {
    let mut called = Vec::new();
    b.callees(&mut called);
    called.sort_unstable();
    called.dedup();
    let known = |f: Name| sigs(&f).and_then(|s| s.c_fn).map(|c| (f, c));
    called.into_iter().filter_map(known).collect()
}

/// Those that say how long an array, a string or the like is, each with those that take such a thing (`Own.Arrays.lens`).
fn lengths(b: &FnBody, sigs: &Sigs) -> Vec<(Name, Vec<Name>)> {
    let called = c_functions(b, sigs);
    let tell = called.iter().filter(|(_, c)| c.tells_length());
    let takes = |l: CFn| {
        let these = called.iter().filter(|(_, c)| l.tells_length_for(*c));
        these.map(|(f, _)| f.clone()).collect()
    };
    tell.map(|(f, c)| (f.clone(), takes(*c))).collect()
}

/// The functions that `b` calls which say how long an array is, compare numbers, and write a slot of an array (`Own.Arrays`).
fn arrays(b: &FnBody, sigs: &Sigs) -> [Vec<Name>; 3] {
    let called = c_functions(b, sigs);
    let of = |is: &dyn Fn(CFn) -> bool| {
        let these = called.iter().filter(|(_, c)| is(*c));
        these.map(|(f, _)| f.clone()).collect()
    };
    [
        of(&|f| f == CFn::Array(ArrayOp::GetSize)),
        of(&|f| f == CFn::Nat(NatOp::DecLt)),
        of(&|f| matches!(f, CFn::Array(ArrayOp::Set | ArrayOp::FSet))),
    ]
}

impl Taken<'_> {
    /// What `Own.takesOk` asks.
    fn takes_ok(
        &self,
        old: &FnBody,
        new: &Decl,
        flags: FxSet<VarId>,
        found: &mut Found,
    ) -> Res<()> {
        // (of each place, whatever the answer to another question is: the proved check wants to know who holds the object where)
        let mut again = None;
        for (s, who) in &mut found.sites {
            if !self.site_ok(s, who)? && again.is_none() {
                again = Some(format!("a field of x_{} may be read again", s.x));
            }
        }
        for (s, at) in &mut found.slots {
            if !self.slot_ok(s, at)? && again.is_none() {
                again = Some(format!(
                    "a slot of x_{} may be read before it's written",
                    s.g
                ));
            }
        }
        let body = self.c.body;
        let mut m = Marks {
            unread: clean(&flags, old),
            flags,
            behind: Vec::new(),
            forced: Vec::new(),
            gone: found.gone.clone(),
            lengths: found.lengths.clone(),
        };
        let same = self.arrays_ok(&found.arrays, &found.lengths)
            && self.took(&mut m, Aside::default(), body, &old.instrs, &old.term);
        // (only what isn't empty: that's what a join point has that isn't told of)
        found.forced = m
            .forced
            .into_iter()
            .filter(|(_, b)| !b.is_empty())
            .collect();
        if !same {
            return Err("other code than before".into());
        }
        if !m.unread {
            return Err("the old code reads an answer of the new".into());
        }
        if !self.c.blocks.iter().all(|b| clean(&self.released, b.body)) {
            return Err("what a field held is read again".into());
        }
        if let Some(why) = again {
            return Err(why);
        }
        let mut ready = self.spots(first(&self.c, new, self.sigs), body)?;
        for (j, q) in &self.cert.0 {
            ready &= self.spots(q.state(), self.c.block(*j)?.body)?;
        }
        match ready {
            true => Ok(()),
            false => Err("a place takes something else than it counts".into()),
        }
    }
}

/// The answers of the places in `b`, and what's bound at those that empty slots.
fn flag(b: &FnBody, places: &Placed, out: &mut FxSet<VarId>) {
    fn bound(is: &[Instr], t: &Terminal, out: &mut FxSet<VarId>) {
        out.extend(is.iter().filter_map(|i| match i {
            Instr::Vdecl(z, ..) => Some(*z),
            _ => None,
        }));
        if let Terminal::Case { alts, .. } = t {
            alts.iter().for_each(|a| {
                let b = alt_body(a);
                bound(&b.instrs, &b.term, out);
            });
        }
    }
    for (k, i) in b.instrs.iter().enumerate() {
        if let Instr::Jdecl(j, _, b0) = i {
            flag(b0, places, out);
            match places.behind(*j) {
                Some(Place::Fields(_)) => {
                    if let Some(Instr::Vdecl(f, ..)) = b.instrs.get(k + 1) {
                        out.insert(*f);
                    }
                    return;
                }
                // (the way there is what the place does, and nothing else)
                Some(Place::Slot(s)) => {
                    out.insert(s.e);
                    return bound(&b.instrs[k + 1..], &b.term, out);
                }
                None => {}
            }
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| flag(alt_body(a), places, out));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::opt::own::Sig;
    use crate::opt::take::take;
    use crate::types::{CtorInfo, DeclInfo, IrType, Param};
    use IrType::{Object, TObject, UInt8};
    use std::rc::Rc;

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

    fn sigs(f: &Name) -> Option<Rc<Sig>> {
        let f = f.to_string();
        let (params, ret) = match f.as_str() {
            "T.looks" => (vec![param(1, true)], Object),
            "T.f" => (vec![param(1, false), param(9, true)], Object),
            "T.lent" => (vec![param(1, true), param(9, true)], Object),
            _ => (vec![param(1, false)], Object),
        };
        Some(Rc::new(Sig {
            params,
            untouched: Vec::new(),
            c: false,
            ret,
            held: Vec::new(),
            held_ret: false,
            element: None,
            on_array: None,
            c_fn: None,
            counted: false,
        }))
    }

    /// `T.f x_1 @&x_9 := …`, or `T.lent @&x_1 @&x_9 := …`.
    fn function(name: &str, instrs: Vec<Instr>, term: Terminal) -> Decl {
        let name = Name::from_dotted(name);
        Decl::Fdecl {
            params: sigs(&name).expect("one of these").params.clone(),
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
        taken(old, new, &sites.to_vec().into(), &sigs).0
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
