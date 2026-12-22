//! EXPERIMENT, not for main: a loop's state in registers (Space memory, design-loop-state-2026-12-22).
//!
//! A function that calls itself last, with arguments that are cells it alone holds and whose fields it
//! knows, gets a second copy of its code for that state: a join point whose parameters are the cells
//! and their contents. There a known field is the variable that holds it, `isShared` of such a cell is
//! 0, counts that cancel are left out, and a store into such a cell waits until something else could
//! see it. No cell is made or freed differently.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitObj, LitVal, Nat, Param,
    Terminal, VarId,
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
pub enum Shape {
    Any(IrType),
    /// A cell the function alone holds, its constructor if a path looked at it, and known fields:
    /// whether the store of each may wait, and what it holds.
    Cell(Option<CtorInfo>, Vec<(u32, bool, Shape)>),
}

impl Shape {
    /// For the checker's prototype: `any`, or `cell`, its constructor, and its fields.
    pub fn text(&self, out: &mut String) {
        use std::fmt::Write as _;
        match self {
            Shape::Any(_) => out.push_str(" any"),
            Shape::Cell(c, fs) => {
                match c {
                    None => out.push_str(" cell _"),
                    Some(c) => {
                        let l = ((u64::from(c.size) << 16) + u64::from(c.usize) << 16)
                            + u64::from(c.ssize)
                            + 1;
                        let _ = write!(out, " cell {} {}", c.cidx, if c.is_ref() { l } else { 0 });
                    }
                }
                let _ = write!(out, " {}", fs.len());
                for (i, w, f) in fs {
                    let _ = write!(out, " {i} {}", u8::from(*w));
                    f.text(out);
                }
            }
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
        if !k.alone {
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
            }) => {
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
            if self.out > MAX_OUT {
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
                    if self.known(s, v).alone && self.known(s, v).delta == 0 {
                        // (what is there already isn't stored again)
                        let slot = self.known(s, v).slots.entry(*i).or_insert((w, true));
                        if slot.0 != w {
                            *slot = (w, true);
                        }
                    } else {
                        self.escape(s, &[*y], &mut out);
                        let y = self.arg_out(s, y, &mut out)?;
                        out.push(Instr::Set(v, *i, y));
                        self.known(s, v).slots.insert(*i, (w, false));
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

/// `d` with the copy of its loop, and how many cells' contents it keeps in variables.
pub fn unpack(d: &Decl) -> Option<(Decl, usize, Vec<Shape>)> {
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
        Some((b, ps, p.next, p.met, p.jumps))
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
        if cells(&want) == 0 {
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
        let n = cells(&want);
        return Some((new, n, want));
    }
    None
}

/// Whether the only Lean code `d` runs is its own, and it calls itself last only: then it's on a stack
/// once at a time, whatever its frame.
pub fn once_on_a_stack(d: &Decl, is_extern: &dyn Fn(&Name) -> bool) -> bool {
    fn go(b: &FnBody, me: &Name, is_extern: &dyn Fn(&Name) -> bool) -> bool {
        let last = b.instrs.len();
        b.instrs.iter().enumerate().all(|(k, i)| match i {
            Instr::Vdecl(x, _, Expr::Fap(f, ys)) => {
                ys.is_empty()
                    || is_extern(f)
                    || (f == me && k + 1 == last && b.term == Terminal::Ret(Arg::Var(*x)))
            }
            Instr::Vdecl(_, _, Expr::Ap(..)) => false,
            Instr::Jdecl(_, _, b) => go(b, me, is_extern),
            _ => true,
        }) && match &b.term {
            Terminal::Case { alts, .. } => alts.iter().all(|a| go(a.body(), me, is_extern)),
            _ => true,
        }
    }
    match d {
        Decl::Fdecl { name, body, .. } => go(body, name, is_extern),
        Decl::Extern { .. } => true,
    }
}
