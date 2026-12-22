//! spec 048 FR7: a loop's state in variables.
//!
//! A function that calls itself last, with arguments that are cells it alone holds and whose fields it
//! knows, gets a second copy of its code for that state: a join point whose parameters are the cells
//! and their contents. There a known field is the variable that holds it, `isShared` of such a cell is
//! 0, counts that cancel are left out, and a store into such a cell waits until something else could
//! see it. No cell is made or freed differently.
//!
//! This only proposes: [`super::own::same_loops`], proved in Lean, compares the result with what it was made
//! of, and a function it refuses is compiled as it was.

#![forbid(unsafe_code)]

use std::cell::Cell;
use std::collections::BTreeMap;

use super::own::{self, Part, State};
use crate::c_types;
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{
    Alt, Arg, Callable, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitObj, LitVal,
    Nat, Param, Terminal, VarId,
};

/// What a variable of the old code is in the new one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val {
    Var(VarId),
    Erased,
    /// What `isShared` answered, known.
    Num(u64),
}

/// What is known of an object, by the variable of the new code that holds it.
#[derive(Clone, Default, Debug)]
struct Known {
    info: Option<CtorInfo>,
    /// The function holds the one reference to it, or to the one cell that holds it.
    alone: bool,
    /// Its fields, and whether the store of each still waits.
    slots: BTreeMap<u32, (Val, bool)>,
    /// References the old code has taken and the new one has not, yet.
    delta: i64,
    check: bool,
}

/// The state the copy of a loop is for: of one argument, or field.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Shape {
    Any(IrType),
    /// A cell the function alone holds, its constructor if a path looked at it, and known fields:
    /// whether the store of each may wait, and what it holds.
    Cell(Option<CtorInfo>, Vec<(u32, bool, Shape)>),
}

impl Shape {
    /// For the check, in the order [`Pass::given`] makes the copy's parameters in.
    fn parts(&self, out: &mut Vec<Part>) {
        match self {
            Shape::Any(_) => out.push(Part::Any),
            Shape::Cell(c, fields) => {
                out.push(Part::Cell(c.as_ref().map(own::kind), fields.len()));
                for (i, waits, f) in fields {
                    out.push(Part::Field(*i, *waits));
                    f.parts(out);
                }
            }
        }
    }

    /// [`Shapes::text`].
    fn text(&self, out: &mut String) {
        use std::fmt::Write as _;
        match self {
            Shape::Any(_) => out.push_str(" any"),
            Shape::Cell(c, fields) => {
                match c.as_ref().map(own::kind) {
                    None => out.push_str(" cell _"),
                    Some((k, layout)) => _ = write!(out, " cell {k} {layout}"),
                }
                let _ = write!(out, " {}", fields.len());
                for (i, waits, f) in fields {
                    let _ = write!(out, " {i} {}", u8::from(*waits));
                    f.text(out);
                }
            }
        }
    }

    /// This with one thing said otherwise: whether a store waits, a constructor, a field fewer.
    fn damaged(&self, say: &mut dyn FnMut(&'static str, Shape)) {
        let Shape::Cell(c, fields) = self else { return };
        let other = match c {
            None => None,
            Some(c) => Some(CtorInfo {
                cidx: c.cidx + 1,
                ..c.clone()
            }),
        };
        if other.is_some() {
            say(
                "a state with another constructor",
                Shape::Cell(other, fields.clone()),
            );
            say(
                "a state without its constructor",
                Shape::Cell(None, fields.clone()),
            );
        }
        for k in 0..fields.len() {
            let mut waits = fields.clone();
            waits[k].1 = !waits[k].1;
            let what = match waits[k].1 {
                true => "a state with a store more that waits",
                false => "a state with a store fewer that waits",
            };
            say(what, Shape::Cell(c.clone(), waits));
            let mut next = fields.clone();
            next[k].0 += 1;
            say("a state with the next field", Shape::Cell(c.clone(), next));
            fields[k].2.damaged(&mut |what, h| {
                let mut fields = fields.clone();
                fields[k].2 = h;
                say(what, Shape::Cell(c.clone(), fields));
            });
        }
    }

    fn cells(&self) -> usize {
        match self {
            Shape::Any(_) => 0,
            Shape::Cell(_, s) => 1 + s.iter().map(|s| s.2.cells()).sum::<usize>(),
        }
    }

    /// How many fields it knows, of all its cells.
    fn fields(&self) -> usize {
        match self {
            Shape::Any(_) => 0,
            Shape::Cell(_, s) => s.len() + s.iter().map(|s| s.2.fields()).sum::<usize>(),
        }
    }

    fn nothing_waits(&mut self) {
        if let Shape::Cell(_, s) = self {
            for (_, waits, f) in s {
                *waits = false;
                f.nothing_waits();
            }
        }
    }

    /// The stores that wait in the state `o` may wait in this one.
    fn waits(&mut self, o: &Shape) {
        if let (Shape::Cell(_, s), Shape::Cell(_, t)) = (self, o) {
            for (i, waits, f) in s {
                if let Some((_, w, g)) = t.iter().find(|(k, ..)| k == i) {
                    *waits |= w;
                    f.waits(g);
                }
            }
        }
    }

    /// What both say.
    fn meet(&self, o: &Shape) -> Shape {
        match (self, o) {
            (Shape::Cell(c, s), Shape::Cell(d, t)) if c.is_none() || d.is_none() || c == d => {
                let both = s.iter().filter_map(|(i, w, a)| {
                    let (_, v, b) = t.iter().find(|(k, ..)| k == i)?;
                    Some((*i, *w || *v, a.meet(b)))
                });
                Shape::Cell(c.clone().filter(|_| c == d), both.collect())
            }
            (Shape::Any(t), Shape::Any(u)) if t == u => Shape::Any(t.clone()),
            _ => Shape::Any(IrType::TObject),
        }
    }
}

/// `h` without what its copy never uses, for the parameters `h` makes, in order.
fn prune(h: &Shape, used: &mut std::slice::Iter<bool>) -> (Shape, bool) {
    let mut any = *used.next().unwrap_or(&true);
    let Shape::Cell(c, fields) = h else {
        return (h.clone(), any);
    };
    let mut kept = Vec::new();
    for (i, waits, f) in fields {
        let (f, u) = prune(f, used);
        if u || *waits {
            kept.push((*i, *waits, f));
            any = true;
        }
    }
    (Shape::Cell(c.clone(), kept), any)
}

/// Notes in `used` what the code `b` uses, but the parameters `ps` it only hands on to the next round of
/// `l`.
fn uses(b: &FnBody, l: JoinPointId, ps: &[Param], used: &mut FxSet<VarId>) {
    fn args(used: &mut FxSet<VarId>, ys: &[Arg]) {
        for y in ys {
            if let Arg::Var(x) = y {
                used.insert(*x);
            }
        }
    }
    for i in &b.instrs {
        match i {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, ys) | Expr::Fap(_, ys) | Expr::Pap(_, ys) => args(used, ys),
                Expr::Reuse(x, _, _, ys) | Expr::Ap(x, ys) => {
                    args(used, ys);
                    used.insert(*x);
                }
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => {
                    used.insert(*x);
                }
                Expr::Lit(..) => {}
            },
            Instr::Jdecl(_, _, jb) => uses(jb, l, ps, used),
            Instr::Set(x, _, y) => args(used, &[Arg::Var(*x), *y]),
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => used.extend([*x, *y]),
            Instr::SetTag(x, _) | Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x) => {
                used.insert(*x);
            }
        }
    }
    match &b.term {
        Terminal::Ret(a) => args(used, &[*a]),
        Terminal::Jmp(j, ys) => {
            for (k, y) in ys.iter().enumerate() {
                if *j != l || *y != Arg::Var(ps[k].x) {
                    args(used, &[*y]);
                }
            }
        }
        Terminal::Case { x, alts, .. } => {
            used.insert(*x);
            for a in alts {
                uses(a.body(), l, ps, used);
            }
        }
        Terminal::Unreachable => {}
    }
}

/// How often the code reads or writes memory of the program's objects.
fn work(b: &FnBody) -> usize {
    let one = |i: &Instr| match i {
        Instr::Vdecl(_, _, Expr::Proj(..) | Expr::IsShared(_)) => 1,
        Instr::Set(..) | Instr::Inc { .. } | Instr::Dec { .. } => 1,
        Instr::Jdecl(_, _, b) => work(b),
        _ => 0,
    };
    let below = match &b.term {
        Terminal::Case { alts, .. } => alts.iter().map(|a| work(a.body())).sum(),
        _ => 0,
    };
    b.instrs.iter().map(one).sum::<usize>() + below
}

/// The most instructions the copies may have, all together.
const MAX_OUT: usize = 4000;

/// The most fields a loop's state may have: each is a variable of the copy.
const MAX_STATE: usize = 100;

/// How often the pass may look at an object, all together: a cell may hold another one twice, which holds a
/// third one twice, and so on. A function that needs more is left as it is.
const MAX_LOOKS: usize = 50_000;

struct Pass<'a> {
    me: &'a Name,
    params: &'a [Param],
    next: VarId,
    /// The copy to jump to, and for which state.
    target: Option<(JoinPointId, Vec<Shape>)>,
    /// The states met where the function calls itself.
    met: Vec<Vec<Shape>>,
    jumps: usize,
    out: usize,
    /// How often it looked at an object ([`MAX_LOOKS`]).
    looks: Cell<usize>,
    /// The function's result type.
    ret: IrType,
}

/// The state on one path of the old code.
#[derive(Clone, Default)]
struct St<'a> {
    env: FxMap<VarId, Val>,
    known: FxMap<VarId, Known>,
    /// Which object a variable says is shared.
    flags: FxMap<VarId, VarId>,
    joins: FxMap<JoinPointId, (&'a [Param], &'a FnBody)>,
    depth: usize,
}

type Res<T> = Option<T>;

impl<'a> Pass<'a> {
    /// The pass looks at an object: whether that was once too often. It then ends soon, with nothing.
    fn tired(&self) -> bool {
        self.looks.set(self.looks.get() + 1);
        self.looks.get() > MAX_LOOKS
    }

    /// Whether `w` is the object `v`, or holds it in a field known.
    fn holds(&self, s: &St, w: Val, v: VarId) -> bool {
        let Val::Var(c) = w else { return false };
        let below = |k: &Known| k.slots.values().any(|f| self.holds(s, f.0, v));
        c == v || self.tired() || s.known.get(&c).is_some_and(below)
    }

    fn fresh(&mut self) -> VarId {
        self.next += 1;
        self.next
    }

    fn arg(&self, s: &St, a: &Arg) -> Res<Val> {
        match a {
            Arg::Erased => Some(Val::Erased),
            Arg::Var(x) => s.env.get(x).copied(),
        }
    }

    /// The variable that holds what `x` does, made for a number.
    fn var(&mut self, s: &St, x: VarId, out: &mut Vec<Instr>) -> Res<VarId> {
        match *s.env.get(&x)? {
            Val::Var(v) => Some(v),
            Val::Erased => None,
            Val::Num(n) => {
                let v = self.fresh();
                let e = Expr::Lit(LitVal::Num(Nat::Small(n)), LitObj::default());
                out.push(Instr::Vdecl(v, IrType::UInt8, e));
                Some(v)
            }
        }
    }

    fn arg_out(&mut self, s: &St, a: &Arg, out: &mut Vec<Instr>) -> Res<Arg> {
        match a {
            Arg::Erased => Some(Arg::Erased),
            Arg::Var(x) => match *s.env.get(x)? {
                Val::Erased => Some(Arg::Erased),
                _ => Some(Arg::Var(self.var(s, *x, out)?)),
            },
        }
    }

    /// Takes the references to `x` that wait to be taken.
    fn sync_one(&mut self, s: &mut St, x: VarId, out: &mut Vec<Instr>) {
        let Some(&Known { delta, check, .. }) = s.known.get(&x) else {
            return;
        };
        if delta == 0 {
            return;
        }
        // (its count is no longer one: what waits is done while the cell still is the function's)
        self.flush(s, x, out);
        self.shared(s, x);
        out.push(Instr::Inc {
            x,
            n: delta as u32,
            check,
            persistent: false,
        });
        if let Some(k) = s.known.get_mut(&x) {
            k.delta = 0;
        }
    }

    /// [`Pass::sync_one`] for every object: something else may give references back.
    fn sync(&mut self, s: &mut St, out: &mut Vec<Instr>) {
        let mut up: Vec<VarId> = (s.known.iter())
            .filter(|(_, k)| k.delta != 0)
            .map(|(&v, _)| v)
            .collect();
        up.sort_unstable();
        for x in up {
            self.sync_one(s, x, out);
        }
    }

    /// Does the stores into `v`, and into the cells it holds, that wait.
    fn flush(&mut self, s: &mut St, v: VarId, out: &mut Vec<Instr>) {
        let Some(k) = s.known.get(&v) else { return };
        if !k.alone || self.tired() {
            return;
        }
        let slots: Vec<(u32, Val, bool)> = k.slots.iter().map(|(i, (w, d))| (*i, *w, *d)).collect();
        for (i, w, dirty) in slots {
            if let Val::Var(c) = w {
                self.flush(s, c, out);
            }
            if dirty {
                let a = match w {
                    Val::Var(c) => Arg::Var(c),
                    _ => Arg::Erased,
                };
                out.push(Instr::Set(v, i, a));
                if let Some(k) = s.known.get_mut(&v) {
                    k.slots.insert(i, (w, false));
                }
            }
        }
    }

    /// Something else may hold `v`, and so what it holds.
    fn shared(&mut self, s: &mut St, v: VarId) {
        s.flags.retain(|_, o| *o != v);
        let Some(k) = s.known.get_mut(&v) else { return };
        if std::mem::take(&mut k.alone) {
            let held: Vec<Val> = k.slots.values().map(|w| w.0).collect();
            for w in held {
                if let Val::Var(c) = w {
                    self.shared(s, c);
                }
            }
        }
    }

    /// `v` may have been given away, changed or freed, and the cells it holds with it.
    fn forget(&mut self, s: &mut St, v: VarId) {
        s.flags.retain(|_, o| *o != v);
        if let Some(k) = s.known.remove(&v)
            && k.alone
        {
            for (w, _) in k.slots.into_values() {
                if let Val::Var(c) = w {
                    self.forget(s, c);
                }
            }
        }
    }

    /// Something else gets `ys`.
    fn escape(&mut self, s: &mut St, ys: &[Arg], out: &mut Vec<Instr>) {
        self.sync(s, out);
        for y in ys {
            if let Arg::Var(x) = y
                && let Some(Val::Var(v)) = s.env.get(x).copied()
            {
                self.flush(s, v, out);
                self.forget(s, v);
            }
        }
    }

    /// The state of `w`, for a copy of the loop.
    fn shape(&self, s: &St, w: Val, t: &IrType) -> Shape {
        let Val::Var(v) = w else {
            return Shape::Any(t.clone());
        };
        match s.known.get(&v) {
            Some(Known {
                info,
                alone: true,
                slots,
                delta: 0,
                ..
            }) if !self.tired() => {
                // (any object may be there in a later round)
                let of = |w: Val| self.shape(s, w, &IrType::TObject);
                Shape::Cell(
                    info.clone(),
                    slots.iter().map(|(i, (w, d))| (*i, *d, of(*w))).collect(),
                )
            }
            _ => Shape::Any(t.clone()),
        }
    }

    /// The arguments of a jump to the copy for `h`, when `w` is in that state.
    fn fits(&mut self, s: &mut St, w: Val, h: &Shape, args: &mut Vec<Val>) -> bool {
        args.push(w);
        let Shape::Cell(c, fields) = h else {
            return !matches!(w, Val::Num(_));
        };
        let Val::Var(v) = w else { return false };
        let Some(k) = s.known.get(&v) else {
            return false;
        };
        if !k.alone || k.delta != 0 || (c.is_some() && k.info != *c) {
            return false;
        }
        for (i, _, f) in fields {
            let Some(&(w, _)) = s.known[&v].slots.get(i) else {
                return false;
            };
            if !self.fits(s, w, f, args) {
                return false;
            }
        }
        true
    }

    /// Does the stores that wait into fields `h` says nothing of.
    fn flush_rest(&mut self, s: &mut St, w: Val, h: &Shape, out: &mut Vec<Instr>) {
        let Val::Var(v) = w else { return };
        let Shape::Cell(_, fields) = h else {
            self.flush(s, v, out);
            return;
        };
        let slots: Vec<(u32, Val, bool)> = s.known[&v]
            .slots
            .iter()
            .map(|(i, (w, d))| (*i, *w, *d))
            .collect();
        for (i, w, dirty) in slots {
            let field = fields.iter().find(|(k, ..)| *k == i);
            if let Some((_, _, f)) = field {
                self.flush_rest(s, w, f, out);
            } else if let Val::Var(c) = w {
                self.flush(s, c, out);
            }
            if dirty && !field.is_some_and(|f| f.1) {
                let a = match w {
                    Val::Var(c) => Arg::Var(c),
                    _ => Arg::Erased,
                };
                out.push(Instr::Set(v, i, a));
            }
        }
    }

    fn known<'s>(&self, s: &'s mut St, v: VarId) -> &'s mut Known {
        s.known.entry(v).or_default()
    }

    fn body(&mut self, b: &'a FnBody, s: &mut St<'a>, mut out: Vec<Instr>) -> Res<FnBody> {
        for (k, i) in b.instrs.iter().enumerate() {
            self.out += 1;
            if self.out > MAX_OUT || self.looks.get() > MAX_LOOKS {
                return None;
            }
            match i {
                // (a boxed 0: there is nothing to count or to free)
                Instr::Inc { x, .. } | Instr::Dec { x, .. } | Instr::Del(x)
                    if s.env.get(x) == Some(&Val::Erased) => {}
                Instr::Jdecl(j, ps, jb) => {
                    s.joins.insert(*j, (ps, jb));
                }
                Instr::Inc { x, n, check, .. } => {
                    let v = self.var(s, *x, &mut out)?;
                    let k = self.known(s, v);
                    k.delta += i64::from(*n);
                    k.check |= check;
                }
                Instr::Dec { x, n, check, .. } => {
                    let v = self.var(s, *x, &mut out)?;
                    let k = self.known(s, v);
                    if k.delta >= i64::from(*n) {
                        k.delta -= i64::from(*n);
                        continue;
                    }
                    self.sync(s, &mut out);
                    self.flush(s, v, &mut out);
                    out.push(Instr::Dec {
                        x: v,
                        n: *n,
                        check: *check,
                        persistent: false,
                    });
                    if self.known(s, v).alone {
                        self.forget(s, v);
                    } else {
                        // (what still holds it, if anything does, can't change it while the code can
                        // see it)
                        s.flags.retain(|_, o| *o != v);
                    }
                }
                Instr::Set(x, i, y) => {
                    let v = self.var(s, *x, &mut out)?;
                    let w = self.arg(s, y)?;
                    // (on a way no run takes, a cell may be stored into itself)
                    let itself = self.holds(s, w, v);
                    if self.known(s, v).alone && self.known(s, v).delta == 0 && !itself {
                        // (what is there already isn't stored again)
                        let slot = self.known(s, v).slots.entry(*i).or_insert((w, true));
                        if slot.0 != w {
                            *slot = (w, true);
                        }
                    } else {
                        self.escape(s, &[*y], &mut out);
                        let y = self.arg_out(s, y, &mut out)?;
                        out.push(Instr::Set(v, *i, y));
                        let slots = &mut self.known(s, v).slots;
                        slots.remove(i);
                        if !itself {
                            slots.insert(*i, (w, false));
                        }
                    }
                }
                Instr::SetTag(x, c) => {
                    let v = self.var(s, *x, &mut out)?;
                    self.known(s, v).info = None;
                    out.push(Instr::SetTag(v, *c));
                }
                Instr::USet(x, i, y) => {
                    let (v, w) = (self.var(s, *x, &mut out)?, self.var(s, *y, &mut out)?);
                    out.push(Instr::USet(v, *i, w));
                }
                Instr::SSet(x, i, o, y, t) => {
                    let (v, w) = (self.var(s, *x, &mut out)?, self.var(s, *y, &mut out)?);
                    out.push(Instr::SSet(v, *i, *o, w, t.clone()));
                }
                Instr::Del(x) => {
                    let v = self.var(s, *x, &mut out)?;
                    if self.known(s, v).delta != 0 {
                        self.sync(s, &mut out);
                    }
                    out.push(Instr::Del(v));
                    s.known.remove(&v);
                }
                Instr::Vdecl(x, _, Expr::Fap(f, ys))
                    if f == self.me
                        && !ys.is_empty()
                        && k + 1 == b.instrs.len()
                        && b.term == Terminal::Ret(Arg::Var(*x)) =>
                {
                    return self.again(s, ys, out);
                }
                Instr::Vdecl(x, t, e) => self.expr(s, *x, t, e, &mut out)?,
            }
        }
        match &b.term {
            Terminal::Unreachable => Some(FnBody {
                instrs: out,
                term: Terminal::Unreachable,
            }),
            Terminal::Ret(a) => {
                self.escape(s, &[*a], &mut out);
                let a = self.arg_out(s, a, &mut out)?;
                Some(FnBody {
                    instrs: out,
                    term: Terminal::Ret(a),
                })
            }
            Terminal::Jmp(j, ys) => {
                let (ps, jb) = *s.joins.get(j)?;
                if s.depth > 20 {
                    return None;
                }
                let vs = ys.iter().map(|y| self.arg(s, y)).collect::<Res<Vec<_>>>()?;
                for (p, v) in ps.iter().zip(vs) {
                    s.env.insert(p.x, v);
                }
                s.depth += 1;
                self.body(jb, s, out)
            }
            Terminal::Case { tid, x, x_ty, alts } => self.case(s, tid, *x, x_ty, alts, out),
        }
    }

    fn case(
        &mut self,
        s: &mut St<'a>,
        tid: &Name,
        x: VarId,
        x_ty: &IrType,
        alts: &'a [Alt],
        out: Vec<Instr>,
    ) -> Res<FnBody> {
        let pick = |n: u32| {
            let named = alts
                .iter()
                .find(|a| matches!(a, Alt::Ctor(c, _) if c.cidx == n));
            named.or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))))
        };
        let v = match *s.env.get(&x)? {
            Val::Num(n) => return self.body(pick(n as u32)?.body(), s, out),
            Val::Erased => return None,
            Val::Var(v) => v,
        };
        if let Some(c) = s.known.get(&v).and_then(|k| k.info.clone()) {
            return self.body(pick(c.cidx)?.body(), s, out);
        }
        // (what waits goes on waiting on each path)
        let flag = s.flags.get(&v).copied();
        let named: Vec<u32> = alts
            .iter()
            .filter_map(|a| match a {
                Alt::Ctor(c, _) => Some(c.cidx),
                Alt::Default(_) => None,
            })
            .collect();
        let mut new = Vec::with_capacity(alts.len());
        for a in alts {
            let mut s = s.clone();
            let is = match a {
                Alt::Ctor(c, _) => Some(c.cidx),
                Alt::Default(_) if flag.is_some() && named == [1] => Some(0),
                Alt::Default(_) if flag.is_some() && named == [0] => Some(1),
                Alt::Default(_) => None,
            };
            if let (Some(o), Some(n)) = (flag, is) {
                self.known(&mut s, o).alone = n == 0;
                // (a second look at the answer finds the same, whatever became of the cell)
                for w in s.env.values_mut().filter(|w| **w == Val::Var(v)) {
                    *w = Val::Num(n.into());
                }
            }
            if let (None, Alt::Ctor(c, _)) = (flag, a)
                && x_ty.is_obj()
            {
                self.known(&mut s, v).info = Some(c.clone());
            }
            let b = self.body(a.body(), &mut s, Vec::new())?;
            new.push(match a {
                Alt::Ctor(c, _) => Alt::Ctor(c.clone(), b),
                Alt::Default(_) => Alt::Default(b),
            });
        }
        Some(FnBody {
            instrs: out,
            term: Terminal::Case {
                tid: tid.clone(),
                x: v,
                x_ty: x_ty.clone(),
                alts: new,
            },
        })
    }

    fn expr(
        &mut self,
        s: &mut St<'a>,
        x: VarId,
        t: &IrType,
        e: &Expr,
        out: &mut Vec<Instr>,
    ) -> Res<()> {
        let args = |p: &mut Self, s: &St, ys: &[Arg], out: &mut Vec<Instr>| {
            ys.iter()
                .map(|y| p.arg_out(s, y, out))
                .collect::<Res<Vec<_>>>()
        };
        let new = match e {
            Expr::Proj(i, y) => {
                let v = self.var(s, *y, out)?;
                if let Some(&(w, _)) = s.known.get(&v).and_then(|k| k.slots.get(i)) {
                    s.env.insert(x, w);
                    return Some(());
                }
                let n = self.fresh();
                self.known(s, v).slots.insert(*i, (Val::Var(n), false));
                s.env.insert(x, Val::Var(n));
                out.push(Instr::Vdecl(n, t.clone(), Expr::Proj(*i, v)));
                return Some(());
            }
            Expr::IsShared(y) => {
                let v = self.var(s, *y, out)?;
                let k = self.known(s, v);
                if k.alone && k.delta == 0 {
                    s.env.insert(x, Val::Num(0));
                    return Some(());
                }
                // (of any object: two variables may hold the same one)
                self.sync(s, out);
                let n = self.fresh();
                s.flags.insert(n, v);
                s.env.insert(x, Val::Var(n));
                out.push(Instr::Vdecl(n, t.clone(), Expr::IsShared(v)));
                return Some(());
            }
            Expr::Ctor(c, ys) if c.is_ref() => {
                let vs = ys.iter().map(|y| self.arg(s, y)).collect::<Res<Vec<_>>>()?;
                let ys = args(self, s, ys, out)?;
                let n = self.fresh();
                let slots = (0..).zip(vs.into_iter().map(|v| (v, false))).collect();
                s.known.insert(
                    n,
                    Known {
                        info: Some(c.clone()),
                        alone: true,
                        slots,
                        ..Known::default()
                    },
                );
                s.env.insert(x, Val::Var(n));
                out.push(Instr::Vdecl(n, t.clone(), Expr::Ctor(c.clone(), ys)));
                return Some(());
            }
            Expr::Ctor(..) | Expr::Lit(..) => e.clone(),
            Expr::Reset(..) | Expr::Reuse(..) => return None,
            Expr::UProj(i, y) => Expr::UProj(*i, self.var(s, *y, out)?),
            Expr::SProj(i, o, y) => Expr::SProj(*i, *o, self.var(s, *y, out)?),
            Expr::Box(u, y) => Expr::Box(u.clone(), self.var(s, *y, out)?),
            Expr::Unbox(y) => Expr::Unbox(self.var(s, *y, out)?),
            Expr::Fap(f, ys) => {
                self.escape(s, ys, out);
                Expr::Fap(f.clone(), args(self, s, ys, out)?)
            }
            Expr::Pap(f, ys) => {
                self.escape(s, ys, out);
                Expr::Pap(f.clone(), args(self, s, ys, out)?)
            }
            Expr::Ap(y, ys) => {
                let all: Vec<Arg> = [Arg::Var(*y)]
                    .into_iter()
                    .chain(ys.iter().copied())
                    .collect();
                self.escape(s, &all, out);
                Expr::Ap(self.var(s, *y, out)?, args(self, s, ys, out)?)
            }
        };
        let n = self.fresh();
        s.env.insert(x, Val::Var(n));
        out.push(Instr::Vdecl(n, t.clone(), new));
        Some(())
    }

    /// The function calls itself last: a jump to the copy for the state it is in, or the call.
    fn again(&mut self, s: &mut St<'a>, ys: &[Arg], mut out: Vec<Instr>) -> Res<FnBody> {
        let vs = ys.iter().map(|y| self.arg(s, y)).collect::<Res<Vec<_>>>()?;
        let shapes = vs
            .iter()
            .zip(self.params)
            .map(|(w, p)| self.shape(s, *w, &p.ty));
        let shapes: Vec<Shape> = shapes.collect();
        self.met.push(shapes);
        if let Some((l, want)) = self.target.clone() {
            let mut args = Vec::new();
            if vs
                .iter()
                .zip(&want)
                .all(|(w, h)| self.fits(s, *w, h, &mut args))
            {
                self.sync(s, &mut out);
                for (w, h) in vs.iter().zip(&want) {
                    self.flush_rest(s, *w, h, &mut out);
                }
                self.jumps += 1;
                let args = args.into_iter().map(|w| match w {
                    Val::Var(v) => Arg::Var(v),
                    _ => Arg::Erased,
                });
                return Some(FnBody {
                    instrs: out,
                    term: Terminal::Jmp(l, args.collect()),
                });
            }
        }
        self.escape(s, ys, &mut out);
        let ys = ys
            .iter()
            .map(|y| self.arg_out(s, y, &mut out))
            .collect::<Res<Vec<_>>>()?;
        let n = self.next + 1;
        self.next = n;
        out.push(Instr::Vdecl(
            n,
            self.ret.clone(),
            Expr::Fap(self.me.clone(), ys),
        ));
        Some(FnBody {
            instrs: out,
            term: Terminal::Ret(Arg::Var(n)),
        })
    }

    /// Parameters for a value in state `h`: `s` knows them.
    fn given(&mut self, s: &mut St, h: &Shape, borrow: bool, ps: &mut Vec<Param>) -> Val {
        let t = match h {
            Shape::Any(t) => t.clone(),
            Shape::Cell(..) => IrType::Object,
        };
        let x = self.fresh();
        ps.push(Param { x, borrow, ty: t });
        if let Shape::Cell(c, fields) = h {
            let mut slots = BTreeMap::new();
            for (i, waits, f) in fields {
                slots.insert(*i, (self.given(s, f, false, ps), *waits));
            }
            let k = Known {
                info: c.clone(),
                alone: true,
                slots,
                ..Known::default()
            };
            s.known.insert(x, k);
        }
        Val::Var(x)
    }
}

/// `d` with the copy of its loop, and the state that is for, unless there is nothing to gain.
fn propose(d: &Decl) -> Option<(Decl, JoinPointId, Shapes)> {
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
    let (next, l) = super::recompute_max_ids(params, body);
    let l = l + 1;
    let run = |next: VarId, target: Option<(JoinPointId, Vec<Shape>)>, hot: bool| {
        let mut p = Pass {
            me: name,
            params,
            next,
            target: target.clone(),
            met: Vec::new(),
            jumps: 0,
            out: 0,
            looks: Cell::new(0),
            ret: ty.clone(),
        };
        let mut s = St::default();
        let mut ps = Vec::new();
        match (&target, hot) {
            (Some((_, shapes)), true) => {
                for (q, h) in params.iter().zip(shapes) {
                    let v = p.given(&mut s, h, q.borrow, &mut ps);
                    s.env.insert(q.x, v);
                }
            }
            _ => s.env.extend(params.iter().map(|q| (q.x, Val::Var(q.x)))),
        }
        let b = p.body(body, &mut s, Vec::new())?;
        (p.looks.get() <= MAX_LOOKS).then_some((b, ps, p.next, p.met, p.jumps))
    };
    let cells = |s: &[Shape]| s.iter().map(Shape::cells).sum::<usize>();
    let (plain, _, _, met, _) = run(next, None, false)?;
    let fields = |s: &[Shape]| s.iter().map(Shape::fields).sum::<usize>();
    let mut want = met.iter().max_by_key(|m| cells(m))?.clone();
    // (one path has made a cell, another has only read it: what both know, if that isn't less)
    for m in &met {
        let both: Vec<Shape> = m.iter().zip(&want).map(|(a, b)| a.meet(b)).collect();
        if cells(&both) == cells(&want) && fields(&both) == fields(&want) {
            want = both;
        }
    }
    // (which stores wait, the copy itself says)
    want.iter_mut().for_each(Shape::nothing_waits);
    for _ in 0..12 {
        if cells(&want) == 0 || fields(&want) > MAX_STATE {
            return None;
        }
        let (hot, ps, n, met, jumps) = run(next, Some((l, want.clone())), true)?;
        if jumps == 0 {
            // the state the copy itself comes back in, as far as it is the one it was made for
            let best = met.into_iter().max_by_key(|m| {
                let both: Vec<Shape> = m.iter().zip(&want).map(|(a, b)| a.meet(b)).collect();
                cells(&both)
            })?;
            want = best.iter().zip(&want).map(|(a, b)| a.meet(b)).collect();
            want.iter_mut().for_each(Shape::nothing_waits);
            continue;
        }
        let mut used = FxSet::default();
        uses(&hot, l, &ps, &mut used);
        let used: Vec<bool> = ps.iter().map(|p| used.contains(&p.x)).collect();
        let mut used = used.iter();
        let mut better: Vec<Shape> = Vec::new();
        for (k, h) in want.iter().enumerate() {
            let mut h = h.clone();
            for m in &met {
                h.waits(&m[k]);
            }
            better.push(prune(&h, &mut used).0);
        }
        if better != want {
            want = better;
            continue;
        }
        // (nothing to gain: the state says nothing the code asks for)
        if work(&hot) >= work(&plain) {
            return None;
        }
        let (first, _, n, _, entries) = run(n, Some((l, want.clone())), false)?;
        if entries == 0 {
            return None;
        }
        let state = Shapes {
            vars: ps.iter().map(|p| p.x).collect(),
            of: want,
        };
        let mut b = first;
        b.instrs.insert(0, Instr::Jdecl(l, ps, hot));
        let mut info = info.clone();
        (info.max_var, info.max_jp) = (n, l);
        let new = Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body: b,
            info,
        };
        return Some((new, l, state));
    }
    None
}

/// The state a copy of the loop is for: what is known of each of the function's parameters, and the copy's variables that
/// hold it.
pub struct Shapes {
    vars: Vec<VarId>,
    of: Vec<Shape>,
}

impl Shapes {
    /// For the check, given the function's parameters.
    fn state(&self, params: &[Param]) -> Option<State> {
        let mut parts = Vec::new();
        self.of.iter().for_each(|h| h.parts(&mut parts));
        State::new(params, &parts, &self.vars)
    }

    /// As the comparison with Lean's check reads it.
    pub fn text(&self) -> String {
        let mut text = format!("shapes {}", self.vars.len());
        self.vars.iter().for_each(|v| text += &format!(" {v}"));
        self.of.iter().for_each(|h| h.text(&mut text));
        text
    }

    /// Each with one thing said otherwise, and what, for that comparison.
    pub fn damaged(&self) -> Vec<(&'static str, Shapes)> {
        let mut out = Vec::new();
        for k in 0..self.of.len() {
            self.of[k].damaged(&mut |what, h| {
                let (vars, mut of) = (self.vars.clone(), self.of.clone());
                of[k] = h;
                out.push((what, Shapes { vars, of }));
            });
        }
        out
    }
}

/// A function with a copy of its loop. Only [`unpack`] makes one, and nobody can change it: what is compiled is
/// what the check saw.
pub struct Unpacked {
    decl: Decl,
    copy: JoinPointId,
    state: Shapes,
}

impl Unpacked {
    pub fn decl(&self) -> &Decl {
        &self.decl
    }

    pub fn state(&self) -> &Shapes {
        &self.state
    }

    /// What the check says of `new` in place of its own code, made of `old`, with a copy for `state`: for the
    /// comparison with Lean's, too.
    pub fn verdict(
        &self,
        old: &Decl,
        new: &Decl,
        state: &Shapes,
        sigs: &dyn Fn(&Name) -> Option<own::Sig>,
        c_alone: &dyn Fn(&Name) -> bool,
    ) -> Result<(), String> {
        let state = state.state(old.params()).ok_or("other state")?;
        own::same_loops(old, new, &[(self.copy, state)], sigs, c_alone)
    }
}

/// What came of a function's proposal.
pub enum Outcome {
    /// It has no loop whose state is worth keeping in variables.
    Nothing,
    Unpacked(Unpacked),
    /// A check said no, and why.
    Refused(Unpacked, String),
}

/// `d` with its loop's state in variables, where the checks say yes to that: `d` counts its references
/// right ([`own::certify`]), and the new code does what `d` did. `sigs` as for that; `c_alone`: whether a
/// function is one of C's that [`runs_alone`].
pub fn unpack(
    d: &Decl,
    sigs: &dyn Fn(&Name) -> Option<own::Sig>,
    c_alone: &dyn Fn(&Name) -> bool,
) -> Outcome {
    let Some((decl, copy, state)) = propose(d) else {
        return Outcome::Nothing;
    };
    let new = Unpacked { decl, copy, state };
    let checked =
        own::certify(d, sigs).and_then(|_| new.verdict(d, &new.decl, &new.state, sigs, c_alone));
    match checked {
        Ok(()) => Outcome::Unpacked(new),
        Err(e) => Outcome::Refused(new, e),
    }
}

/// The operations of `lean.h` on numbers of fixed width, for each of [`UNSIGNED`].
const UNSIGNED_OPS: [&str; 18] = [
    "add",
    "sub",
    "mul",
    "div",
    "mod",
    "land",
    "lor",
    "xor",
    "shift_left",
    "shift_right",
    "complement",
    "neg",
    "log2",
    "dec_eq",
    "dec_lt",
    "dec_le",
    "of_nat",
    "to_nat",
];
const UNSIGNED: [&str; 5] = ["uint8", "uint16", "uint32", "uint64", "usize"];

/// Its operations on natural numbers and integers, and on arrays and strings.
const OTHERS: [&str; 73] = [
    "nat_add",
    "nat_sub",
    "nat_mul",
    "nat_div",
    "nat_mod",
    "nat_pow",
    "nat_gcd",
    "nat_land",
    "nat_lor",
    "nat_lxor",
    "nat_shiftl",
    "nat_shiftr",
    "nat_log2",
    "nat_pred",
    "nat_dec_eq",
    "nat_dec_lt",
    "nat_dec_le",
    "nat_to_int",
    "nat_abs",
    "int_add",
    "int_sub",
    "int_mul",
    "int_div",
    "int_mod",
    "int_ediv",
    "int_emod",
    "int_neg",
    "int_neg_succ_of_nat",
    "int_dec_eq",
    "int_dec_lt",
    "int_dec_le",
    "int_dec_nonneg",
    "array_get_size",
    "array_size",
    "array_fget",
    "array_uget",
    "array_get",
    "array_fset",
    "array_uset",
    "array_set",
    "array_fswap",
    "array_swap",
    "array_uswap",
    "array_push",
    "array_pop",
    "mk_empty_array_with_capacity",
    "mk_empty_byte_array",
    "byte_array_size",
    "byte_array_fget",
    "byte_array_uget",
    "byte_array_get",
    "byte_array_fset",
    "byte_array_uset",
    "byte_array_set",
    "byte_array_push",
    "sarray_size",
    "string_push",
    "string_append",
    "string_length",
    "string_dec_eq",
    "string_dec_lt",
    "string_hash",
    "string_get_byte_fast",
    "string_utf8_byte_size",
    "string_utf8_at_end",
    "string_utf8_get",
    "string_utf8_get_fast",
    "string_utf8_next",
    "string_utf8_next_fast",
    "string_utf8_prev",
    "string_utf8_set",
    "string_utf8_extract",
    "string_utf8_extract_fast",
];

/// Whether the C function `symbol`, which the declaration `d` stands for, runs no code of Lean's, and sees and
/// changes only what it gets to from its arguments: what the proof takes for granted of a call in a loop
/// (`Own.Local`), and why such a loop is on the stack only once at a time, whatever its frame. Not for a `d` with
/// other types than the function's, which a C compiler refuses.
pub fn runs_alone(symbol: &str, d: &impl Callable) -> bool {
    listed(symbol) && c_types::refused(symbol, d).is_none()
}

/// Whether `symbol` is on the list of those functions. Every other one, of the runtime's or a user's, is taken to do
/// anything (tasks, references, promises and thunks among them).
fn listed(symbol: &str) -> bool {
    let Some(name) = symbol.strip_prefix("lean_") else {
        return false;
    };
    let converts = |t: &str, op: &str| {
        op.strip_prefix("to_")
            .is_some_and(|to| to != t && UNSIGNED.contains(&to))
    };
    OTHERS.contains(&name)
        || name.split_once('_').is_some_and(|(t, op)| {
            UNSIGNED.contains(&t) && (UNSIGNED_OPS.contains(&op) || converts(t, op))
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::DeclInfo;

    /// spec 048 FR7: on a way that no run takes, a cell may be stored into itself: `x_1` is counted once more,
    /// and yet found not to be shared. The pass goes on; it followed the cell into itself for ever, and `Std`
    /// has such a function (`manyItems.go`).
    #[test]
    fn a_cell_stored_into_itself_ends_the_pass() {
        let object = |x| Param {
            x,
            borrow: false,
            ty: IrType::TObject,
        };
        let f = Name::from_dotted("T.f");
        let ret = |instrs: Vec<Instr>, x| FnBody {
            instrs,
            term: Terminal::Ret(Arg::Var(x)),
        };
        let bool = |cidx| CtorInfo {
            name: Name::from_dotted("Bool"),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let more = Instr::Inc {
            x: 1,
            n: 1,
            check: true,
            persistent: false,
        };
        let again = |x| Instr::Vdecl(x, IrType::TObject, Expr::Fap(f.clone(), vec![Arg::Var(1)]));
        for field in [Arg::Var(1), Arg::Var(4)] {
            // (into itself, or into a cell that holds it)
            let pair = Expr::Ctor(CtorInfo { size: 1, ..bool(1) }, vec![Arg::Var(1)]);
            let alone = vec![
                Instr::Vdecl(4, IrType::Object, pair),
                Instr::Set(1, 0, field),
                again(5),
            ];
            let asked = Instr::Vdecl(3, IrType::UInt8, Expr::IsShared(1));
            let alts = vec![
                Alt::Ctor(bool(0), ret(alone, 5)),
                Alt::Ctor(bool(1), ret(vec![again(6)], 6)),
            ];
            let d = Decl::Fdecl {
                name: f.clone(),
                params: vec![object(1)],
                ty: IrType::TObject,
                body: FnBody {
                    instrs: vec![more.clone(), asked],
                    term: Terminal::Case {
                        tid: Name::from_dotted("Bool"),
                        x: 3,
                        x_ty: IrType::UInt8,
                        alts,
                    },
                },
                info: DeclInfo {
                    sorry_dep: None,
                    max_jp: 9,
                    max_var: 99,
                },
            };
            assert!(!matches!(
                unpack(&d, &|_| None, &|_| true),
                Outcome::Unpacked(_)
            ));
        }
    }

    /// spec 048 FR7: a cell may hold another one twice, which holds a third one twice: at sixty of them the pass
    /// would look at the last one 2^60 times. It gives up, and the function stays as it was.
    #[test]
    fn cells_held_twice_by_one_another_end_the_pass() {
        let f = Name::from_dotted("T.f");
        let pair = CtorInfo {
            name: Name::from_dotted("T.two"),
            cidx: 1,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let mut instrs = Vec::new();
        for x in 1..=60 {
            instrs.push(Instr::Inc {
                x,
                n: 1,
                check: true,
                persistent: false,
            });
            let held = Expr::Ctor(pair.clone(), vec![Arg::Var(x); 2]);
            instrs.push(Instr::Vdecl(x + 1, IrType::Object, held));
        }
        let again = Expr::Fap(f.clone(), vec![Arg::Var(61)]);
        instrs.push(Instr::Vdecl(62, IrType::Object, again));
        let d = Decl::Fdecl {
            name: f,
            params: vec![Param {
                x: 1,
                borrow: false,
                ty: IrType::TObject,
            }],
            ty: IrType::Object,
            body: FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(62)),
            },
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 9,
                max_var: 99,
            },
        };
        assert!(!matches!(
            unpack(&d, &|_| None, &|_| true),
            Outcome::Unpacked(_)
        ));
    }

    /// spec 048 FR7: a declaration of a user's that names one of the list's functions, with other types than
    /// that has, stands for no function anything is known of.
    #[test]
    fn an_extern_with_other_types_is_no_c_function_of_leans() {
        let add = |params: [IrType; 2], result| {
            let one = |(x, ty)| Param {
                x,
                borrow: true,
                ty,
            };
            Decl::Extern {
                name: Name::from_dotted("T.add"),
                params: (1..).zip(params).map(one).collect(),
                ty: result,
                ext: Vec::new(),
            }
        };
        use IrType::{TObject, UInt8, UInt64};
        assert!(runs_alone(
            "lean_nat_add",
            &add([TObject, TObject], TObject)
        ));
        assert!(!runs_alone("lean_nat_add", &add([TObject, TObject], UInt8)));
        assert!(!runs_alone(
            "lean_nat_add",
            &add([TObject, UInt64], TObject)
        ));
    }

    /// spec 048 FR7: every name on the list of C functions a loop may call is one of `lean.h`'s that takes and
    /// gives back objects and numbers only, or an extern of the library itself, and what runs Lean's code, keeps
    /// something or tells of an object itself is not on it.
    #[test]
    fn every_c_function_a_loop_may_call_is_leans() {
        // (no address of the program's own, and no `void`)
        const TYPES: [&str; 11] = [
            "lean_object*",
            "bool",
            "uint8_t",
            "uint16_t",
            "uint32_t",
            "uint64_t",
            "size_t",
            "double",
            "float",
            "unsigned",
            "",
        ];
        let plain = |f: c_types::CFunction| {
            let mut types = f.ty.split(['(', ')', ',']).map(str::trim);
            types.all(|t| TYPES.contains(&t))
        };
        // (an extern of `Init`'s, exported by the runtime and in no header)
        let extern_only = "lean_string_utf8_extract_fast";
        let known = |f: &str| c_types::in_header(f).is_some_and(plain) || f == extern_only;
        let numbers = UNSIGNED.iter().flat_map(|t| {
            let ops = UNSIGNED_OPS.iter().map(move |op| format!("lean_{t}_{op}"));
            ops.chain(UNSIGNED.iter().map(move |to| format!("lean_{t}_to_{to}")))
        });
        for f in numbers {
            assert_eq!(listed(&f), known(&f), "{f}");
        }
        for f in OTHERS {
            assert!(known(&format!("lean_{f}")), "{f} is not Lean's");
        }
        for f in [
            "lean_st_ref_get",
            "lean_st_ref_set",
            "lean_st_ref_ptr_eq",
            "lean_task_spawn",
            "lean_task_get",
            "lean_io_promise_new",
            "lean_thunk_get",
            "lean_apply_1",
            "lean_io_mono_ms_now",
            "lean_io_initializing",
            "lean_is_exclusive",
            "lean_ptr_addr",
            "lean_dbg_trace_if_shared",
            "lean_runtime_mark_persistent",
            "lean_panic_fn",
            "nat_add",
            "my_function",
            "lean_nat_add_too",
        ] {
            assert!(!listed(f), "{f}");
        }
    }
}
