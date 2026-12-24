//! spec 048 FR8: whether a function with a copy of its loop, whose state is in variables, does what it
//! did: `proofs/ir-ownership/Own/Loop.lean` in Rust, function by function, under its names. What the
//! proof says of a function accepted there (`Own.loops_ok`): whatever a call of it does, the old one did,
//! with the same result and the same objects, and it ends where that ended.
//!
//! `cargo xtask oracle ir-ownership` compares the two on real functions and on damaged ones. Lean's
//! version sees less of the IR than there is: what it leaves out is compared here ([`Both::same_expr`] says
//! what), so this one refuses more, never less.

use super::*;

/// The most steps of a way through both codes (`Own.sameLoops`).
const FUEL: usize = 100_000;

/// What a variable of the new code holds: what one of the old does, an object, or a number (`Own.Key`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::opt) enum Key {
    Old(VarId),
    Obj(usize),
    Num(u64),
}

/// References to an object that the old code has taken and the new one has not, yet.
#[derive(Clone, Debug)]
struct Due {
    object: usize,
    n: u64,
    /// The old code took one without asking whether it is a tagged scalar.
    unasked: bool,
}

/// What is known where both codes stand (`Own.Two`): `p` tells of the new one's counts and the old one's
/// fields.
#[derive(Clone)]
struct Two {
    p: St,
    names: Vec<(Key, VarId)>,
    /// Fields of opened objects that the new code has not written yet.
    wait: Vec<(usize, u32)>,
    due: Vec<Due>,
}

/// The state a copy of the loop is for, its parameters bound: nothing is due in it.
#[derive(Clone, Debug)]
pub(in crate::opt) struct State {
    p: Entry,
    names: Vec<(Key, VarId)>,
    wait: Vec<(usize, u32)>,
}

/// One value of a [`State`], in the order of the copy's parameters.
pub(in crate::opt) enum Part {
    /// Nothing is known of it.
    Any,
    /// A cell the function holds alone, its constructor, and how many fields are known; each follows, after
    /// its number and whether a store into it may wait.
    Cell(Option<Kind>, usize),
    Field(u32, bool),
}

impl State {
    /// The state where the parameters `params` of a function that promises `untouched`, and takes `held` held once,
    /// hold what `parts` say, in the variables `vars` of the copy.
    pub fn new(
        params: &[Param],
        untouched: &[bool],
        held: &[bool],
        parts: &[Part],
        vars: &[VarId],
    ) -> Option<State> {
        let mut s = State {
            p: Entry {
                env: Vec::new(),
                objs: Vec::new(),
            },
            names: Vec::new(),
            wait: Vec::new(),
        };
        let (mut parts, mut vars) = (parts.iter(), vars.iter().copied());
        for (k, q) in params.iter().enumerate() {
            let w = if is_obj(&q.ty) {
                let own = given(k, q, untouched, held);
                Val::Ref(s.value(own, &mut parts, &mut vars)?)
            } else {
                let Part::Any = parts.next()? else {
                    return None;
                };
                s.names.push((Key::Old(q.x), vars.next()?));
                Val::Imm(None)
            };
            s.p.env.insert(0, (q.x, w));
        }
        (parts.next().is_none() && vars.next().is_none()).then_some(s)
    }

    fn value(
        &mut self,
        own: Obj,
        parts: &mut std::slice::Iter<Part>,
        vars: &mut dyn Iterator<Item = VarId>,
    ) -> Option<usize> {
        let r = self.p.objs.len();
        self.names.push((Key::Obj(r), vars.next()?));
        match parts.next()? {
            Part::Any => self.p.objs.push(own),
            Part::Cell(tag, n) => {
                self.p.objs.push(Obj {
                    own: 1,
                    opened: true,
                    asked: true,
                    tag: *tag,
                    ..Obj::default()
                });
                let mut slots = Vec::new();
                for _ in 0..*n {
                    let Part::Field(i, waits) = parts.next()? else {
                        return None;
                    };
                    let own = Obj {
                        own: 1,
                        ..Obj::default()
                    };
                    slots.push((*i, Val::Ref(self.value(own, parts, vars)?)));
                    if *waits {
                        self.wait.insert(0, (r, *i));
                    }
                }
                self.p.objs[r].masked = slots.iter().map(|k| k.0).collect();
                self.p.objs[r].slots = slots;
            }
            Part::Field(..) => return None,
        }
        Some(r)
    }
}

/// An object that is a number after all, or persistent: nothing counts it.
fn uncounted(p: &St, s: usize) -> bool {
    p.objs[s].immediate || p.objs[s].persistent
}

/// The types values of the code have here: by them, two variables that hold one value hold the same bits
/// (`Own.ty`).
fn bits(t: &IrType) -> Option<u8> {
    Some(match t {
        IrType::Object | IrType::TObject | IrType::Tagged => 0,
        IrType::UInt8 => 1,
        IrType::UInt16 => 2,
        IrType::UInt32 => 3,
        IrType::UInt64 => 4,
        IrType::USize => 5,
        IrType::Float => 6,
        IrType::Float32 => 7,
        // (the state of the world, which nothing reads)
        IrType::Erased | IrType::Void => 15,
        IrType::Struct(..) | IrType::Union(..) => return None,
    })
}

/// A number as the IR writes it where it is one by its type, or a tagged scalar.
fn number(t: &IrType, e: &Expr) -> Option<u64> {
    match e {
        Expr::Lit(LitVal::Num(n), _) => n.to_u64().filter(|n| !is_obj(t) || *n < 1 << 63),
        _ => None,
    }
}

/// Whether a variable of type `t` holds the number `n` as it is.
fn holds(t: &IrType, n: u64) -> bool {
    match t {
        IrType::UInt8 => n < 1 << 8,
        IrType::UInt16 => n < 1 << 16,
        IrType::UInt32 => n < 1 << 32,
        IrType::UInt64 | IrType::USize => true,
        IrType::Object | IrType::TObject | IrType::Tagged => n < 1 << 63,
        _ => false,
    }
}

/// Whether both say the same value: what is there already isn't stored again.
fn same_val(a: Val, b: Val) -> bool {
    match (a, b) {
        (Val::Ref(a), Val::Ref(b)) => a == b,
        (Val::Imm(Some(a)), Val::Imm(Some(b))) => a == b,
        _ => false,
    }
}

fn same_alts(xs: &[Alt], ys: &[Alt]) -> bool {
    xs.len() == ys.len()
        && xs.iter().zip(ys).all(|z| match z {
            (Alt::Ctor(c, _), Alt::Ctor(d, _)) => kind(c) == kind(d) && c.is_ref() == d.is_ref(),
            (Alt::Default(_), Alt::Default(_)) => true,
            _ => false,
        })
}

fn no_repeat(ps: &[Param]) -> bool {
    let mut seen = FxSet::default();
    ps.iter().all(|p| seen.insert(p.x))
}

impl Two {
    fn named(&self, k: Key, u: VarId) -> bool {
        self.names.contains(&(k, u))
    }

    /// Whether `u` holds the value `w` says.
    fn val_is(&self, u: VarId, w: Val) -> bool {
        match w {
            Val::Ref(s) => {
                let o = &self.p.objs[s];
                self.named(Key::Obj(s), u)
                    || matches!(o.tag, Some((n, 0)) if o.immediate && self.named(Key::Num(n.into()), u))
            }
            Val::Imm(Some(n)) => self.named(Key::Num(n), u),
            _ => false,
        }
    }

    /// The boxed 0.
    fn is_zero(&self, w: Val) -> bool {
        match w {
            Val::Imm(n) => n == Some(0),
            Val::Ref(s) => self.p.objs[s].immediate && self.p.objs[s].tag == Some((0, 0)),
            Val::Flag(_) => false,
        }
    }

    /// The new `u` is bound to what `k` says.
    fn bind_new(&mut self, u: VarId, k: Key) {
        self.names.retain(|n| n.1 != u);
        self.names.insert(0, (k, u));
    }

    /// The old `x` is bound anew.
    fn bind_old(&mut self, x: VarId) {
        self.names.retain(|n| n.0 != Key::Old(x));
    }

    /// The old `x` and the new `u` are bound to one value, which `w` tells of.
    fn bind_both(&mut self, x: VarId, w: Val, u: VarId) {
        self.bind_old(x);
        self.bind_new(
            u,
            match w {
                Val::Ref(s) => Key::Obj(s),
                Val::Imm(Some(n)) => Key::Num(n),
                _ => Key::Old(x),
            },
        );
    }

    /// No object is counted less than the old code has it.
    fn no_due(&self) -> bool {
        let none = |d: &Due| d.n == 0 || uncounted(&self.p, d.object);
        self.due.iter().all(none)
    }

    /// Without the counts that nobody is owed.
    fn settle(&mut self) {
        if self.no_due() {
            self.due.clear();
        }
    }

    /// `s` is not counted less than the old code has it.
    fn apart(&self, s: usize) -> bool {
        self.due.iter().all(|d| {
            d.n == 0 || uncounted(&self.p, d.object) || (d.object != s && self.p.alive(d.object))
        })
    }

    /// `n` more references to `object` are due.
    fn add_due(&mut self, object: usize, n: u64, unasked: bool) {
        match self.due.iter_mut().find(|d| d.object == object) {
            Some(d) => {
                d.n += n;
                d.unasked |= unasked;
            }
            None => self.due.push(Due { object, n, unasked }),
        }
    }

    /// `n` fewer: whether as many were.
    fn take_due(&mut self, object: usize, n: u64) -> bool {
        let Some(d) = self.due.iter_mut().find(|d| d.object == object) else {
            return false;
        };
        let left = d.n.checked_sub(n);
        d.n = left.unwrap_or(d.n);
        left.is_some()
    }

    /// After a step: what still waits is written into objects that are still the function's alone.
    fn after(&mut self) -> Res<()> {
        self.p.tidy_all();
        if self.wait.iter().all(|w| self.p.objs[w.0].opened) {
            Ok(())
        } else {
            Err("an object is used whole while a store into it waits".into())
        }
    }
}

/// What the check goes by (`Own.Both`).
struct Both<'a> {
    me: &'a Name,
    /// Which of its parameters it leaves untouched ([`Sig::untouched`]).
    untouched: Vec<bool>,
    /// Which it takes held once, and whether it returns its result so ([`Sig::held`], [`Sig::held_ret`]).
    held: Vec<bool>,
    held_ret: bool,
    old: Checker<'a>,
    new: Checker<'a>,
    /// Whether a function is one of C's that runs no code of Lean's, and that sees and changes only what
    /// it gets to from its arguments (`Own.Local`).
    c_alone: &'a dyn Fn(&Name) -> bool,
    loops: &'a [(JoinPointId, State)],
}

type Code<'a> = (&'a [Instr], &'a Terminal);

impl<'a> Both<'a> {
    fn old_bits(&self, x: VarId) -> Option<u8> {
        self.old.types.get(x).and_then(bits)
    }

    fn new_bits(&self, u: VarId) -> Option<u8> {
        self.new.types.get(u).and_then(bits)
    }

    /// Whether the new code's `u` holds what the old one's `x` does.
    fn is_it(&self, s: &Two, x: VarId, u: VarId) -> bool {
        self.old_bits(x) == self.new_bits(u)
            && (s.named(Key::Old(x), u) || s.p.env.get(&x).is_some_and(|w| s.val_is(u, *w)))
    }

    /// Whether `z` of the new code is the value `w` says.
    fn arg_val(&self, s: &Two, w: Val, z: &Arg) -> bool {
        match z {
            Arg::Var(u) => self.new_bits(*u) == Some(0) && s.val_is(*u, w),
            Arg::Erased => s.is_zero(w),
        }
    }

    fn arg_is(&self, s: &Two, y: &Arg, z: &Arg) -> bool {
        match (y, z) {
            (Arg::Var(x), Arg::Var(u)) => self.is_it(s, *x, *u),
            (Arg::Erased, Arg::Erased) => true,
            (Arg::Var(x), Arg::Erased) => {
                self.old_bits(*x) == Some(0) && s.p.env.get(x).is_some_and(|w| s.is_zero(*w))
            }
            (Arg::Erased, Arg::Var(u)) => self.new_bits(*u) == Some(0) && s.named(Key::Num(0), *u),
        }
    }

    fn args_are(&self, s: &Two, ys: &[Arg], zs: &[Arg]) -> bool {
        ys.len() == zs.len() && ys.iter().zip(zs).all(|(y, z)| self.arg_is(s, y, z))
    }

    /// Whether both compute the same. Compared besides what the proof's version does: a constructor's name, the types.
    fn same_expr(&self, s: &Two, e: &Expr, f: &Expr) -> bool {
        match (e, f) {
            (Expr::Ctor(c, ys), Expr::Ctor(d, zs)) => c == d && self.args_are(s, ys, zs),
            (Expr::Proj(i, x), Expr::Proj(j, u)) => {
                let waits = match s.p.env.get(x) {
                    Some(Val::Ref(r)) => s.wait.contains(&(*r, *i)),
                    _ => true,
                };
                i == j && self.is_it(s, *x, *u) && !waits
            }
            (Expr::UProj(n, x), Expr::UProj(m, u)) => n == m && self.is_it(s, *x, *u),
            (Expr::SProj(n, o, x), Expr::SProj(m, q, u)) => {
                (n, o) == (m, q) && self.is_it(s, *x, *u)
            }
            (Expr::Unbox(x), Expr::Unbox(u)) => self.is_it(s, *x, *u),
            (Expr::Fap(f, ys), Expr::Fap(g, zs)) if ys.is_empty() => f == g && zs.is_empty(),
            (Expr::Fap(f, ys), Expr::Fap(g, zs)) => {
                f == g
                    && self.args_are(s, ys, zs)
                    && match self.old.element_of(f, ys) {
                        // (what stands for an element is never counted: what waits for the object could not be told
                        // from that)
                        Some((d, _)) => s.p.arg(&d).is_ok_and(|w| s.p.fixed(w)),
                        // (an object it left untouched would be opened again, whatever waited for it)
                        None => {
                            (self.c_alone)(f)
                                && s.no_due()
                                && self.old.sig(f).is_ok_and(|s| !s.untouched.contains(&true))
                        }
                    }
            }
            (Expr::Pap(f, ys), Expr::Pap(g, zs)) => f == g && self.args_are(s, ys, zs),
            (Expr::Lit(a, _), Expr::Lit(b, _)) => a == b,
            (Expr::Box(t, x), Expr::Box(v, u)) => t == v && self.is_it(s, *x, *u),
            (Expr::IsShared(x), Expr::IsShared(u)) => self.is_it(s, *x, *u) && s.no_due(),
            _ => false,
        }
    }

    /// Whether the next instructions of both are one.
    fn same_instr(&self, s: &Two, i: &Instr, j: &Instr) -> bool {
        match (i, j) {
            (Instr::Vdecl(_, t, e), Instr::Vdecl(_, v, f)) => t == v && self.same_expr(s, e, f),
            (Instr::Set(x, i, y), Instr::Set(v, j, z)) => {
                i == j && self.is_it(s, *x, *v) && self.arg_is(s, y, z)
            }
            (Instr::SetTag(x, k), Instr::SetTag(v, l)) => k == l && self.is_it(s, *x, *v),
            (Instr::USet(x, n, y), Instr::USet(v, m, z)) => {
                n == m && self.is_it(s, *x, *v) && self.is_it(s, *y, *z)
            }
            (Instr::SSet(x, n, o, y, t), Instr::SSet(v, m, q, z, u)) => {
                (n, o, t) == (m, q, u) && self.is_it(s, *x, *v) && self.is_it(s, *y, *z)
            }
            (
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                },
                Instr::Dec {
                    x: v,
                    n: m,
                    check: asks,
                    persistent: skips,
                },
            ) => {
                n == m
                    && self.is_it(s, *x, *v)
                    && s.no_due()
                    && (*asks || !check)
                    && (*persistent || !skips)
            }
            (Instr::Del(x), Instr::Del(v)) => self.is_it(s, *x, *v),
            _ => false,
        }
    }

    fn heads(&self, s: &Two, i: &Instr, js: &[Instr]) -> bool {
        js.first().is_some_and(|j| self.same_instr(s, i, j))
    }

    /// What the new code does alone, while the old is at `is`: a store that waited, a count that was due, a
    /// number. Whether it did.
    fn new_only(&self, s: &mut Two, is: &[Instr], js: &[Instr]) -> Res<bool> {
        match js.first() {
            Some(Instr::Jdecl(..)) => Ok(true),
            Some(Instr::Inc {
                x: v,
                n,
                check,
                persistent,
            }) => {
                let k = u64::from(*n);
                let due = s.due.iter().find(|d| {
                    s.named(Key::Obj(d.object), *v) && k <= d.n && !uncounted(&s.p, d.object)
                });
                if let Some(d) = due {
                    if *persistent || !(*check || d.unasked) {
                        return Err("counted without asking what it is".into());
                    }
                    let r = d.object;
                    if !s.take_due(r, k) {
                        return Err("less is due".into());
                    }
                    s.p.no_flags();
                    s.p.close_v(Val::Ref(r))?;
                    s.p.tidy_all();
                    if !s.p.alive(r) {
                        return Err("counted after it may have been freed".into());
                    }
                    if s.p.objs[r].untouched {
                        return Err("counted, and it is to be left untouched".into());
                    }
                    s.p.objs[r].own += k;
                    s.after()?;
                    return Ok(true);
                }
                // (what nothing counts)
                Ok(*check
                    && s.names.iter().any(|(k, u)| {
                        u == v
                            && match k {
                                Key::Obj(r) => uncounted(&s.p, *r),
                                Key::Num(_) => true,
                                Key::Old(_) => false,
                            }
                    }))
            }
            Some(Instr::Set(v, i, z)) => {
                let written = s.wait.iter().position(|&(r, k)| {
                    k == *i
                        && s.named(Key::Obj(r), *v)
                        && (s.p.objs[r].slot(*i)).is_some_and(|w| self.arg_val(s, w, z))
                });
                if let Some(w) = written.map(|k| s.wait[k]) {
                    s.wait.retain(|k| *k != w);
                }
                Ok(written.is_some())
            }
            Some(Instr::Vdecl(v, t, e)) => {
                let Some(k) = number(t, e).filter(|k| holds(t, *k)) else {
                    return Ok(false);
                };
                let named = |s: &Two| {
                    let same = |u: &VarId| self.new_bits(*u) == bits(t);
                    s.names.iter().any(|(n, u)| *n == Key::Num(k) && same(u))
                };
                if let Some(Instr::Vdecl(x, u, f)) = is.first()
                    && number(u, f) == Some(k)
                    && self.old_bits(*x) == bits(t)
                    && !named(s)
                {
                    return Ok(false);
                }
                s.bind_new(*v, Key::Num(k));
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    /// What `x` holds, if it is an object that is counted; none for a number.
    fn counted(&self, p: &St, x: VarId) -> Res<Option<usize>> {
        Ok(match p.env.get(&x).ok_or("nothing there")? {
            Val::Ref(r) => (!uncounted(p, *r)).then_some(*r),
            _ => None,
        })
    }

    /// Whether the new code asks the same of `x`.
    fn same_case(&self, s: &Two, old: &Terminal, js: &[Instr], u: &Terminal) -> bool {
        match (old, u) {
            (
                Terminal::Case { x, x_ty, alts, .. },
                Terminal::Case {
                    x: v,
                    x_ty: v_ty,
                    alts: new,
                    ..
                },
            ) => js.is_empty() && x_ty == v_ty && self.is_it(s, *x, *v) && same_alts(alts, new),
            _ => false,
        }
    }

    /// What the old code does alone, while the new is at `js; u`: where it goes on, if it did.
    fn old_only(&self, s: &mut Two, (js, u): Code<'a>, (is, t): Code<'a>) -> Res<Option<Code<'a>>> {
        let Some((i, rest)) = is.split_first() else {
            return self.old_end(s, (js, u), t);
        };
        let on = Ok(Some((rest, t)));
        match i {
            Instr::Jdecl(..) => on,
            Instr::Inc { x, n, check, .. } => {
                if let Some(r) = self.counted(&s.p, *x)? {
                    if !s.p.alive(r) {
                        return Err("counted after it may have been freed".into());
                    }
                    s.add_due(r, u64::from(*n), !check);
                }
                on
            }
            Instr::Dec { x, n, .. } => match self.counted(&s.p, *x) {
                Ok(Some(r)) if s.p.alive(r) && s.take_due(r, u64::from(*n)) => on,
                Ok(None) if !self.heads(s, i, js) => on,
                _ => Ok(None),
            },
            Instr::Del(x) => {
                let number = match s.p.env.get(x) {
                    Some(Val::Ref(r)) => s.p.objs[*r].immediate,
                    Some(_) => true,
                    None => false,
                };
                if number && !self.heads(s, i, js) {
                    on
                } else {
                    Ok(None)
                }
            }
            Instr::Set(x, k, y) => {
                if self.heads(s, i, js) {
                    return Ok(None);
                }
                let r = s.p.own1(*x)?;
                if !s.apart(r) {
                    return Err("a store into an object that something else may hold".into());
                }
                let (w, was) = (s.p.arg(y), s.p.objs[r].slot(*k));
                self.old.step(&mut s.p, i)?;
                let was = was.ok_or("a store into a field not known to be there")?;
                let w = w?;
                s.after()?;
                if !same_val(was, w) {
                    s.wait.insert(0, (r, *k));
                }
                on
            }
            Instr::Vdecl(x, t, e) => {
                let known = match e {
                    Expr::Proj(k, y) => match s.p.env.get(y) {
                        Some(Val::Ref(r)) => match s.p.objs[*r].slot(*k) {
                            Some(Val::Ref(a)) => {
                                // (without a variable for it no instruction could use it: refused
                                // there at the latest)
                                is_obj(t)
                                    && s.names.iter().any(|n| n.0 == Key::Obj(a))
                                    && !self.heads(s, i, js)
                            }
                            _ => false,
                        },
                        _ => false,
                    },
                    Expr::IsShared(y) => match s.p.env.get(y) {
                        Some(Val::Ref(r)) => {
                            let o = &s.p.objs[*r];
                            o.opened && s.apart(*r) && o.is_object()
                        }
                        _ => false,
                    },
                    _ => number(t, e).is_some_and(|k| {
                        let same = |u: &VarId| self.new_bits(*u) == self.old_bits(*x);
                        s.names.iter().any(|(n, u)| *n == Key::Num(k) && same(u))
                    }),
                };
                if !known {
                    return Ok(None);
                }
                self.old.step(&mut s.p, i)?;
                s.after()?;
                s.bind_old(*x);
                on
            }
            _ => Ok(None),
        }
    }

    /// [`Both::old_only`] at the end of a block.
    fn old_end(&self, s: &mut Two, (js, u): Code<'a>, t: &'a Terminal) -> Res<Option<Code<'a>>> {
        match t {
            Terminal::Jmp(j, ys) => {
                let b = *self.old.at.get(j).ok_or("no such block")?;
                let b = &self.old.blocks[b];
                let vs = s.p.args(ys)?;
                if vs.len() != b.params.len() {
                    return Err("another number of arguments".into());
                }
                if !no_repeat(b.params) {
                    return Err("a parameter twice".into());
                }
                // (what holds an argument holds the parameter)
                let mut names = Vec::new();
                for (p, y) in b.params.iter().zip(ys) {
                    if let Arg::Var(y) = y
                        && self.old_bits(*y) == self.old_bits(p.x)
                    {
                        let same = s.names.iter().filter(|n| n.0 == Key::Old(*y));
                        names.extend(same.map(|n| (Key::Old(p.x), n.1)));
                    }
                }
                let bound = |n: &(Key, VarId)| b.params.iter().any(|p| n.0 == Key::Old(p.x));
                names.extend(s.names.iter().filter(|n| !bound(n)));
                s.names = names;
                for (p, w) in b.params.iter().zip(vs) {
                    s.p.bind(p.x, w);
                }
                Ok(Some((&b.body.instrs, &b.body.term)))
            }
            Terminal::Case { x, alts, .. } if !self.same_case(s, t, js, u) => {
                let known: Option<(Kind, bool)> = match s.p.env.get(x) {
                    Some(Val::Imm(Some(n))) => u32::try_from(*n).ok().map(|n| ((n, 0), false)),
                    Some(Val::Ref(r)) if s.p.alive(*r) => {
                        let o = &s.p.objs[*r];
                        o.tag.map(|k| (k, !o.immediate))
                    }
                    _ => None,
                };
                let Some((k, is_ref)) = known else {
                    return Ok(None);
                };
                let named = alts
                    .iter()
                    .find(|a| matches!(a, Alt::Ctor(c, _) if c.cidx == k.0));
                let b = match named {
                    Some(Alt::Ctor(c, b)) => (kind(c) == k && c.is_ref() == is_ref).then_some(b),
                    _ => (alts.iter().find(|a| matches!(a, Alt::Default(_)))).map(alt_body),
                };
                Ok(b.map(|b| (&b.instrs[..], &b.term)))
            }
            _ => Ok(None),
        }
    }

    /// The value `w` as `q`'s value `t` has it: an object with a name and a reference of its own for each use,
    /// and of the fields lent only those `q` tells of.
    fn fit_v(&self, q: &Entry, n: usize, s: &mut Two, w: Val, t: Option<Val>) -> Res<Val> {
        let n = n.checked_sub(1).ok_or("too deep")?;
        let Some(Val::Ref(t)) = t else { return Ok(w) };
        let next = s.p.objs.len();
        let a = match w {
            Val::Imm(Some(k)) => {
                return Ok(s.p.push(Obj {
                    own: 1,
                    outer: true,
                    immediate: true,
                    tag: Some((u32::try_from(k).map_err(|_| "a number too large")?, 0)),
                    ..Obj::default()
                }));
            }
            Val::Ref(a) => a,
            _ => return Ok(w),
        };
        let mut o = s.p.objs[a].clone();
        if uncounted(&s.p, a) {
            (o.own, o.outer) = (1, true);
        } else if !o.opened {
            if o.in_frame() {
                return Err("an object to be left untouched".into());
            }
            o.own = o.own.min(1);
            s.p.objs[a].own -= o.own;
        } else if !q.objs[t].opened {
            s.p.close_v(w)?;
            return Ok(w);
        } else {
            self.fit_f(q, n, s, a, t)?;
            let (o, want) = (&mut s.p.objs[a], &q.objs[t].masked);
            let same = o.masked.iter().all(|i| want.contains(i))
                && want.iter().all(|i| o.masked.contains(i));
            if !(o.opened && same) {
                return Err("other fields".into());
            }
            o.masked = want.clone();
            return Ok(w);
        }
        let same = s.names.iter().filter(|k| k.0 == Key::Obj(a));
        let more: Vec<_> = same.map(|k| (Key::Obj(next), k.1)).collect();
        s.names.splice(0..0, more);
        Ok(s.p.push(o))
    }

    /// [`Both::fit_v`] for the lent fields of the opened `a`, whose like in `q` is `t`.
    fn fit_f(&self, q: &Entry, mut n: usize, s: &mut Two, a: usize, t: usize) -> Res<()> {
        let v = &q.objs[t];
        for i in s.p.objs[a].masked.clone() {
            n = n.checked_sub(1).ok_or("too deep")?;
            if !s.p.objs[a].opened {
                return Err("an object holds itself".into());
            }
            let w = s.p.objs[a].slot(i).ok_or("an unknown field")?;
            if v.masked.contains(&i) {
                let w = self.fit_v(q, n, s, w, v.slot(i))?;
                s.p.objs[a].slots.insert(0, (i, w));
            } else {
                s.p.close_v(w)?;
                s.p.give_back(a, i)?;
            }
        }
        n.checked_sub(1).ok_or("too deep")?;
        Ok(())
    }

    /// Whether what `z` holds may go into the parameter `p`, which stands for `k` in `e`: its type promises no more
    /// than that of `z` does, or than the old function's parameter (the proof's version sees no difference
    /// between types of objects).
    fn fits_type(&self, e: &State, k: Key, p: &Param, z: &Arg) -> bool {
        let given = match z {
            Arg::Var(u) => self.new.types.get(*u) == Some(&p.ty),
            Arg::Erased => matches!(p.ty, IrType::Tagged | IrType::Erased | IrType::Void),
        };
        let cell = matches!(k, Key::Obj(t) if e.p.objs[t].opened);
        let was = |q: &Param| {
            let held = e.p.env.iter().find(|w| w.0 == q.x).map(|w| w.1);
            q.ty == p.ty
                && (k == Key::Old(q.x) || matches!(held, Some(Val::Ref(t)) if k == Key::Obj(t)))
        };
        given
            || p.ty == IrType::TObject
            || cell && p.ty == IrType::Object
            || self.old.params.iter().any(was)
    }

    /// The function calls itself last, with `ys`; the new code jumps to its copy `l`, with `zs`.
    fn loop_to(&self, s: &Two, l: JoinPointId, ys: &[Arg], zs: &[Arg]) -> Res<()> {
        let e = self.loops.iter().find(|e| e.0 == l).map(|e| &e.1);
        let b = self.new.blocks.iter().find(|b| b.j == l);
        let (Some(e), Some(b)) = (e, b) else {
            return Err("no such loop".into());
        };
        if !s.no_due() || zs.len() != b.params.len() {
            return Err(
                "references are due at a jump, or it gives another number of arguments".into(),
            );
        }
        let vs = s.p.args(ys)?;
        let mut s1 = s.clone();
        let mut ws = Vec::with_capacity(vs.len());
        for (p, w) in self.old.params.iter().zip(&vs) {
            let t = e.p.env.iter().find(|k| k.0 == p.x).map(|k| k.1);
            ws.push(self.fit_v(&e.p, 1000, &mut s1, *w, t)?);
        }
        s1.p.env.clear();
        s1.p.flags.clear();
        for (p, w) in self.old.params.iter().zip(ws) {
            s1.p.bind(p.x, w);
        }
        let numbers = vs.len() == self.old.params.len()
            && (self.old.params.iter().zip(&vs))
                .all(|(p, w)| is_obj(&p.ty) || !matches!(w, Val::Ref(_)));
        let m = guess(&s1.p, &e.p);
        // what each parameter of the copy is given is what it stands for
        let stands = |&(k, u): &(Key, VarId)| {
            let mut given = b.params.iter().zip(zs);
            let Some((p, z)) = given.find(|g| g.0.x == u) else {
                return false;
            };
            self.fits_type(e, k, p, z)
                && match k {
                    Key::Obj(t) => (m.get(t)).is_some_and(|r| self.arg_val(&s1, Val::Ref(*r), z)),
                    Key::Old(x) => {
                        let mut given = self.old.params.iter().zip(ys);
                        given.find(|g| g.0.x == x).is_some_and(|(_, y)| {
                            self.new_bits(u) == self.old_bits(x) && self.arg_is(s, y, z)
                        })
                    }
                    Key::Num(_) => false,
                }
        };
        // every store that waits is one the copy waits for
        let expected = |&(r, i): &(usize, u32)| {
            let mut e = e.wait.iter();
            e.any(|&(t, k)| k == i && m.get(t) == Some(&r))
        };
        // (a number that isn't one there has no place in the copy's state, which `entails` asks for: the proof
        // needs it said before)
        if numbers
            && entails(&s1.p, &e.p, &m)
            && e.names.iter().all(stands)
            && s.wait.iter().all(expected)
        {
            Ok(())
        } else {
            Err("not in the loop's state".into())
        }
    }

    /// The function calls itself last: what it gives, and whether it returns what the call returns.
    fn self_call(&self, (is, t): Code<'a>) -> Option<(bool, &'a [Arg])> {
        match (is, t) {
            ([Instr::Vdecl(x, o, Expr::Fap(f, ys))], Terminal::Ret(Arg::Var(y)))
                if f == self.me && !ys.is_empty() =>
            {
                // (an inlined one gives a `tobj` where the function returns an `obj`)
                Some((x == y && is_obj(o) == is_obj(self.old.ret), ys))
            }
            _ => None,
        }
    }

    /// The old code calls itself last, with `ys`, and the new one goes back to a copy of the loop, or calls
    /// itself too.
    fn last_call(&self, mut s: Two, ys: &[Arg], (js, u): Code<'a>) -> Res<()> {
        if let ([], Terminal::Jmp(l, zs)) = (js, u) {
            return self.loop_to(&s, *l, ys, zs);
        }
        let Some((last, zs)) = self.self_call((js, u)) else {
            let other = matches!((js, u), ([Instr::Vdecl(_, _, Expr::Fap(_, zs))], Terminal::Ret(Arg::Var(_)))
                if !zs.is_empty());
            return Err(if other { "another call" } else { "another end" }.into());
        };
        if !(last && self.args_are(&s, ys, zs) && s.no_due() && s.wait.is_empty()) {
            return Err("another call".into());
        }
        let sig = Sig {
            params: self.old.params.to_vec(),
            untouched: self.untouched.clone(),
            c: false,
            ret: self.old.ret.clone(),
            held: self.held.clone(),
            held_ret: self.held_ret,
            element: None,
            counted: false,
        };
        s.p.call(&sig, ys)
    }

    /// A step of both.
    fn same_step(&self, s: &mut Two, i: &Instr, j: &Instr) -> Res<()> {
        if !self.same_instr(s, i, j) {
            return Err("different instructions".into());
        }
        s.settle();
        let alone = |s: &Two, x: VarId| -> Res<usize> {
            let r = s.p.own1(x)?;
            if !s.apart(r) {
                return Err("a store into an object that something else may hold".into());
            }
            Ok(r)
        };
        match (i, j) {
            (Instr::Vdecl(x, ..), Instr::Vdecl(v, ..)) => {
                self.old.step(&mut s.p, i)?;
                // a number that an object's field may hold gets a name: what it is may be asked of the field
                // later
                if self.old_bits(*x) == Some(0) && s.p.env.get(x) == Some(&Val::Imm(None)) {
                    let o = Obj {
                        own: 1,
                        outer: true,
                        ..Obj::default()
                    };
                    let w = s.p.push(o);
                    s.p.bind(*x, w);
                }
                let w = s.p.var(*x)?;
                s.after()?;
                s.bind_both(*x, w, *v);
                Ok(())
            }
            (Instr::Set(x, k, _), _) => {
                let r = alone(s, *x)?;
                self.old.step(&mut s.p, i)?;
                s.wait.retain(|w| *w != (r, *k));
                s.after()
            }
            (Instr::SetTag(x, _) | Instr::USet(x, ..) | Instr::SSet(x, ..), _) => {
                alone(s, *x)?;
                self.old.step(&mut s.p, i)?;
                s.after()
            }
            (Instr::Dec { .. }, _) => {
                self.old.step(&mut s.p, i)?;
                s.after()
            }
            (Instr::Del(x), _) => {
                let freed = match s.p.env.get(x) {
                    // (the step refuses an object that something else may hold, and one that waits
                    // for a count is alive: this only says it as the proof does)
                    Some(Val::Ref(r)) => Some((*r, s.p.objs[*r].immediate || s.apart(*r))),
                    _ => None,
                };
                self.old.step(&mut s.p, i)?;
                if let Some((r, right)) = freed {
                    if !right {
                        return Err("an object is freed that something else may hold".into());
                    }
                    s.wait.retain(|w| w.0 != r);
                }
                s.after()
            }
            _ => Err("no such step".into()),
        }
    }

    /// Whether the old code `is; t` and the new one `js; u` do the same from `s` on.
    fn both(
        &self,
        mut n: usize,
        mut s: Two,
        (mut is, mut t): Code<'a>,
        (mut js, u): Code<'a>,
    ) -> Res<()> {
        loop {
            n = n.checked_sub(1).ok_or("too long")?;
            if self.new_only(&mut s, is, js)? {
                js = &js[1..];
                continue;
            }
            if let Some(on) = self.old_only(&mut s, (js, u), (is, t))? {
                (is, t) = on;
                continue;
            }
            if let Some((last, ys)) = self.self_call((is, t)) {
                if !last {
                    return Err("the call of itself is not last".into());
                }
                return self.last_call(s, ys, (js, u));
            }
            match (is, js) {
                ([i, is1 @ ..], [j, js1 @ ..]) => {
                    self.same_step(&mut s, i, j)?;
                    (is, js) = (is1, js1);
                }
                ([], []) => return self.ends(n, s, t, u),
                _ => return Err("one code ends first".into()),
            }
        }
    }

    fn ends(&self, mut n: usize, s: Two, t: &'a Terminal, u: &'a Terminal) -> Res<()> {
        match (t, u) {
            (Terminal::Ret(a), Terminal::Ret(b)) => {
                if self.arg_is(&s, a, b) && s.no_due() && s.wait.is_empty() {
                    Ok(())
                } else {
                    Err("another result".into())
                }
            }
            (Terminal::Case { x, alts, .. }, Terminal::Case { alts: new, .. }) => {
                if !self.same_case(&s, t, &[], u) {
                    return Err("another case".into());
                }
                let w = s.p.var(*x)?;
                let names: Vec<u32> = alts
                    .iter()
                    .filter_map(|a| match a {
                        Alt::Ctor(c, _) => Some(c.cidx),
                        Alt::Default(_) => None,
                    })
                    .collect();
                for (a, b) in alts.iter().zip(new) {
                    n = n.checked_sub(1).ok_or("too long")?;
                    if let Some(p) = self.old.enter(s.p.clone(), *x, w, &names, a)? {
                        let mut s = Two { p, ..s.clone() };
                        s.after()?;
                        let (a, b) = (alt_body(a), alt_body(b));
                        self.both(n, s, (&a.instrs, &a.term), (&b.instrs, &b.term))?;
                    }
                }
                n.checked_sub(1).ok_or("too long")?;
                Ok(())
            }
            (Terminal::Unreachable, Terminal::Unreachable) => Ok(()),
            _ => Err("another end".into()),
        }
    }
}

/// Whether `new`, `old` with copies of its loop, does what it did, `loops` being the state each copy is for.
/// `sigs` as for [`certify`]; `c_alone`: the functions of C's that run no code of Lean's and see only what
/// they get to from their arguments.
pub(in crate::opt) fn same_loops(
    old: &Decl,
    new: &Decl,
    loops: &[(JoinPointId, State)],
    sigs: &Sigs,
    c_alone: &dyn Fn(&Name) -> bool,
) -> Result<(), String> {
    let (params, ty) = (old.params(), old.result_type());
    if new.params() != params || new.result_type() != ty || !no_repeat(params) {
        return Err("another signature".into());
    }
    // (the check says no to an object in the frame)
    let frame = FxSet::default();
    let c = Both {
        me: old.name(),
        untouched: sigs(old.name()).map_or(Vec::new(), |s| s.untouched),
        held: sigs(old.name()).map_or(Vec::new(), |s| s.held),
        held_ret: sigs(old.name()).is_some_and(|s| s.held_ret),
        old: Checker::new(old, &frame, sigs)?,
        new: Checker::new(new, &frame, sigs)?,
        c_alone,
        loops,
    };
    let code = (&c.old.body.instrs[..], &c.old.body.term);
    let p = start(params, &c.untouched, &c.held);
    let names = params
        .iter()
        .map(|q| match p.env.get(&q.x) {
            Some(Val::Ref(s)) => (Key::Obj(*s), q.x),
            _ => (Key::Old(q.x), q.x),
        })
        .collect();
    let s = Two {
        p,
        names,
        wait: Vec::new(),
        due: Vec::new(),
    };
    let new = (&c.new.body.instrs[..], &c.new.body.term);
    c.both(FUEL, s, code, new)?;
    for (l, e) in loops {
        let b = (c.new.blocks.iter().find(|b| b.j == *l)).ok_or("no such block")?;
        let opened = |s: usize| e.p.objs[s].opened;
        let quiet = (e.p.objs.iter()).all(|o| o.lenders.iter().all(|&l| !opened(l)));
        if !(no_repeat(b.params) && e.wait.iter().all(|w| opened(w.0)) && quiet) {
            return Err("no state to be in at a jump".into());
        }
        let s = Two {
            p: e.p.state(),
            names: e.names.clone(),
            wait: e.wait.clone(),
            due: Vec::new(),
        };
        c.both(FUEL, s, code, (&b.body.instrs, &b.body.term))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{DeclInfo, LitObj, Nat};
    use IrType::{Object, TObject, Tagged, UInt8, UInt32, UInt64, USize};

    fn param(x: VarId, borrow: bool, ty: IrType) -> Param {
        Param { x, borrow, ty }
    }

    fn function(params: &[Param], ty: IrType, body: FnBody) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted("T.f"),
            params: params.to_vec(),
            ty,
            body,
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 9,
                max_var: 99,
            },
        }
    }

    fn call(x: VarId, ty: IrType, f: &str, ys: &[VarId]) -> Instr {
        let ys = ys.iter().map(|&y| Arg::Var(y)).collect();
        Instr::Vdecl(x, ty, Expr::Fap(Name::from_dotted(f), ys))
    }

    fn lit(x: VarId, ty: IrType, v: LitVal) -> Instr {
        Instr::Vdecl(x, ty, Expr::Lit(v, LitObj::default()))
    }

    fn number(x: VarId, ty: IrType, n: u64) -> Instr {
        lit(x, ty, LitVal::Num(Nat::Small(n)))
    }

    fn text(x: VarId, s: &str) -> Instr {
        lit(x, Object, LitVal::Str(s.into()))
    }

    fn inc(x: VarId, check: bool) -> Instr {
        Instr::Inc {
            x,
            n: 1,
            check,
            persistent: false,
        }
    }

    fn dec(x: VarId, check: bool) -> Instr {
        Instr::Dec {
            x,
            n: 1,
            check,
            persistent: false,
        }
    }

    fn body(instrs: &[Instr], term: Terminal) -> FnBody {
        FnBody {
            instrs: instrs.to_vec(),
            term,
        }
    }

    fn ret(instrs: &[Instr], x: VarId) -> FnBody {
        body(instrs, Terminal::Ret(Arg::Var(x)))
    }

    fn ctor(cidx: u32, size: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted("T.k"),
            cidx,
            size,
            usize: 0,
            ssize: 0,
        }
    }

    /// `instrs`, then the first of `alts` where `x`, a `Bool`, is false, else the second.
    fn case(instrs: &[Instr], x: VarId, x_ty: IrType, alts: [FnBody; 2]) -> FnBody {
        let [no, yes] = alts;
        let term = Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x,
            x_ty,
            alts: vec![Alt::Ctor(ctor(0, 0), no), Alt::Ctor(ctor(1, 0), yes)],
        };
        body(instrs, term)
    }

    /// What the check says of `new` in place of `old`. Of the functions called, those of `C` run no code of
    /// Lean's; they own no argument but `C.take`, and `C.element` reads an element of an array.
    fn check(
        params: &[Param],
        ty: IrType,
        old: &FnBody,
        new: &FnBody,
        loops: &[(JoinPointId, State)],
    ) -> Result<(), String> {
        let sigs = |f: &Name| {
            let f = f.to_string();
            let element = f == "C.element";
            let takes = 0..if element { 4 } else { 1 };
            Some(Sig {
                params: takes.map(|x| param(x, f != "C.take", TObject)).collect(),
                untouched: Vec::new(),
                c: false,
                ret: TObject,
                held: Vec::new(),
                held_ret: false,
                element: element.then_some(Element {
                    array: 1,
                    default: None,
                }),
                counted: false,
            })
        };
        let alone = |f: &Name| f.to_string().starts_with("C.");
        let [old, new] = [old, new].map(|b| function(params, ty.clone(), b.clone()));
        same_loops(&old, &new, loops, &sigs, &alone)
    }

    /// One rule of the check: `wrong` differs from `right` in what only that rule sees, and is refused by it.
    struct Rule {
        rule: &'static str,
        params: Vec<Param>,
        ty: IrType,
        old: FnBody,
        right: FnBody,
        wrong: FnBody,
        why: &'static str,
    }

    fn refused(rules: Vec<Rule>) {
        for r in rules {
            let of = |new: &FnBody| check(&r.params, r.ty.clone(), &r.old, new, &[]);
            assert_eq!(of(&r.right), Ok(()), "{}", r.rule);
            assert_eq!(of(&r.wrong), Err(r.why.into()), "{}", r.rule);
        }
    }

    /// spec 048 FR8: the rules of the check that no damaged copy of a real loop needs. (Taking out any of the
    /// others makes `oracle ir-ownership` fail, taken out one by one on Dec 22 2026; but for three that
    /// change no answer, since another refuses the same: a number for a number at a jump, an object freed
    /// that is the function's alone, and a field read that no variable of the new code holds.)
    #[test]
    fn a_rule_the_damaged_copies_do_not_need_refuses() {
        let shared = |x| Instr::Vdecl(x, UInt8, Expr::IsShared(1));
        let field = |x| Instr::Vdecl(x, TObject, Expr::Proj(0, 1));
        let alone = |is: &[Instr], x| case(&[shared(3)], 3, UInt8, [ret(is, x), ret(&[], 2)]);
        let store = Instr::Set(1, 0, Arg::Var(2));
        let owned = |ty| vec![param(1, false, ty), param(2, false, TObject)];
        let stored = alone(&[field(4), dec(4, true), store.clone(), field(5)], 1);
        let asked = |again: Instr, more: &[Instr]| {
            let is = [more, &[again, dec(1, false)]].concat();
            case(&[shared(3)], 3, UInt8, [ret(&is, 5), ret(&[], 3)])
        };
        let counted = asked(shared(5), &[inc(1, false)]);
        // (the last release comes first in the new code: the store waits)
        let zeros = |first: bool, x| {
            let two = [number(5, UInt8, 0), number(6, Tagged, 0)];
            let (set, free) = (Instr::Set(1, 0, Arg::Var(x)), dec(2, true));
            let last = if first { [set, free] } else { [free, set] };
            alone(&[&two[..], &[field(4), dec(4, true)], &last].concat(), 1)
        };
        let joined = {
            let inner = Instr::Jdecl(4, vec![param(1, false, UInt64)], ret(&[], 1));
            body(&[inner], Terminal::Jmp(4, vec![Arg::Var(2)]))
        };
        let last = |is: &[Instr]| ret(&[is, &[call(5, TObject, "T.f", &[1])]].concat(), 5);
        refused(vec![
            Rule {
                rule: "a number is stored in the type the old code stores it in",
                params: owned(Object),
                ty: TObject,
                old: zeros(true, 6),
                right: zeros(false, 6),
                wrong: zeros(false, 5),
                why: "one code ends first",
            },
            Rule {
                rule: "no field is read that a store still waits for",
                params: owned(Object),
                ty: TObject,
                old: stored.clone(),
                right: stored,
                wrong: alone(&[field(4), dec(4, true), field(5), store], 1),
                why: "one code ends first",
            },
            Rule {
                rule: "a literal is the same one",
                params: vec![param(1, false, UInt64)],
                ty: Object,
                old: ret(&[text(5, "a")], 5),
                right: ret(&[text(5, "a")], 5),
                wrong: ret(&[text(5, "b")], 5),
                why: "different instructions",
            },
            Rule {
                rule: "an object with a reference due is not the function's alone",
                params: owned(Object),
                ty: UInt8,
                old: counted.clone(),
                right: counted,
                wrong: asked(number(5, UInt8, 0), &[]),
                why: "different instructions",
            },
            Rule {
                rule: "a parameter of a join point is bound anew by each jump",
                params: vec![param(1, false, UInt64), param(2, false, UInt64)],
                ty: UInt64,
                old: joined,
                right: ret(&[], 2),
                wrong: ret(&[], 1),
                why: "another result",
            },
            Rule {
                rule: "nothing is due at the call of itself",
                params: vec![param(1, true, TObject)],
                ty: TObject,
                old: last(&[inc(1, true)]),
                right: last(&[inc(1, true)]),
                wrong: last(&[]),
                why: "another call",
            },
        ]);
    }

    /// spec 048 FR8: what the check compares that its proof does not see, since Lean's version reads less of
    /// the IR than there is.
    #[test]
    fn what_the_proof_does_not_see_is_compared() {
        let element = |i| {
            let e = Instr::Vdecl(
                5,
                TObject,
                Expr::Fap(
                    Name::from_dotted("C.element"),
                    vec![Arg::Erased, Arg::Var(1), Arg::Var(i), Arg::Erased],
                ),
            );
            ret(&[e, inc(5, true)], 5)
        };
        let made = |c| {
            let e = Expr::Ctor(c, vec![Arg::Var(1)]);
            ret(&[Instr::Vdecl(5, Object, e)], 5)
        };
        let named = CtorInfo {
            name: Name::from_dotted("T.other"),
            ..ctor(1, 1)
        };
        let on = |ty| {
            case(
                &[],
                2,
                ty,
                [ret(&[], 1), ret(&[text(5, "a"), dec(1, true)], 5)],
            )
        };
        let freed = |check| ret(&[dec(1, check)], 2);
        refused(vec![
            Rule {
                rule: "which element of an array is read",
                params: vec![
                    param(1, true, Object),
                    param(2, false, USize),
                    param(3, false, USize),
                ],
                ty: TObject,
                old: element(2),
                right: element(2),
                wrong: element(3),
                why: "different instructions",
            },
            Rule {
                rule: "a constructor's name",
                params: vec![param(1, false, TObject)],
                ty: Object,
                old: made(ctor(1, 1)),
                right: made(ctor(1, 1)),
                wrong: made(named),
                why: "different instructions",
            },
            Rule {
                rule: "the type a case is said to be of",
                params: vec![param(1, false, TObject), param(2, false, UInt8)],
                ty: TObject,
                old: on(UInt8),
                right: on(UInt8),
                wrong: on(UInt32),
                why: "another case",
            },
            Rule {
                rule: "whether a release asks what it releases",
                params: vec![param(1, false, TObject), param(2, false, UInt64)],
                ty: UInt64,
                old: freed(true),
                right: freed(true),
                wrong: freed(false),
                why: "different instructions",
            },
        ]);
    }

    /// spec 048 FR8: a copy of the loop is entered with what its parameters stand for: a number where the
    /// function has one, and in a type that promises no more than what is given.
    #[test]
    fn a_copy_of_the_loop_is_given_what_its_parameters_say() {
        let params = [param(1, false, TObject), param(2, false, UInt64)];
        // `T.f x_1 x_2`, which goes on with `given`, or ends
        let calls_as = |ty: IrType, given| {
            let go = [
                call(5, UInt64, "C.next", &[2]),
                text(6, "a"),
                call(7, ty, "T.f", &[1, given]),
            ];
            let odd = call(3, UInt8, "C.odd", &[2]);
            case(&[odd], 3, UInt8, [ret(&[], 1), ret(&go, 7)])
        };
        let old = |given| calls_as(TObject, given);
        let new = |a: IrType, b: IrType, given: VarId| {
            let part = |x: VarId, n: VarId, k: VarId| {
                let go = [call(k + 5, UInt64, "C.next", &[n]), text(k + 6, "a")];
                let on = body(
                    &go,
                    Terminal::Jmp(9, vec![Arg::Var(x), Arg::Var(k + given)]),
                );
                case(
                    &[call(k + 3, UInt8, "C.odd", &[n])],
                    k + 3,
                    UInt8,
                    [ret(&[], x), on],
                )
            };
            let copy = part(21, 22, 20);
            let mut b0 = part(1, 2, 0);
            let ps = vec![param(21, false, a), param(22, false, b)];
            b0.instrs.insert(0, Instr::Jdecl(9, ps, copy));
            b0
        };
        let of = |old: &FnBody, new: &FnBody| {
            let state = State::new(&params, &[], &[], &[Part::Any, Part::Any], &[21, 22]).unwrap();
            check(&params, TObject, old, new, &[(9, state)])
        };
        let not = Err("not in the loop's state".to_string());
        assert_eq!(of(&old(5), &new(TObject, UInt64, 5)), Ok(()));
        // (its last call was inlined, and says of another object type what the function returns)
        let as_object = calls_as(Object, 5);
        assert_eq!(of(&as_object, &new(TObject, UInt64, 5)), Ok(()));
        // (an object where a number belongs)
        assert_eq!(of(&old(6), &new(TObject, UInt64, 6)), not);
        assert_eq!(of(&old(5), &new(Object, UInt64, 5)), not);
        assert_eq!(of(&old(5), &new(TObject, UInt32, 5)), not);
        // what the other one is given
        assert_eq!(of(&old(5), &new(TObject, UInt64, 2)), not);
    }
}
