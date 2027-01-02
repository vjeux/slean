//! spec 048 FR8: whether a function that a pass has changed does what it did: `proofs/ir-ownership/Own/Loop.lean`
//! in Rust, function by function, under its names. What the proof says of a function accepted there
//! (`Own.code_ok`): whatever a call of it does, the old one did, with the same result and the same objects, and it
//! ends where that ended.
//!
//! `cargo xtask oracle ir-ownership` compares the two on real functions and on damaged ones. Lean's
//! version sees less of the IR than there is: what it leaves out is compared here ([`Both::same_expr`] says
//! what), so this one refuses more, never less.

use super::*;

/// The most steps from a function's start, or from that of a copy of its loop, or of a pair of blocks, on all ways together
/// (`Own.reach`: on each).
const REACH: usize = 100_000;

/// How deep the comparison of the two codes goes, that of an alternative or of a block that's jumped to being within that of the code before it.
/// (`Own.reach` bounds that too. Each goes on the thread's stack: about 2 KB in optimized code, of a helper thread's 2 MB. No function of `Init`,
/// `Std`, `Lake` or `Lean` goes deeper than 134.)
const DEEPEST: usize = 400;

/// The most states that a pair of blocks is compared from. Where there are more, the two are compared again at each jump, unless they're a
/// loop's: that would have no end.
const MAX_MEETS: usize = 16;

/// What a variable of the new code holds: what one of the old does, an object, or a number (`Own.Key`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::opt) enum Key {
    Old(VarId),
    Obj(usize),
    Num(u64),
}

/// References to an object that the old code has taken and the new one has not, yet.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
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

/// A state that the check starts from: the one a copy of the loop is for, its parameters bound, in which nothing is due; or one that
/// both are in at a jump of both.
#[derive(Clone, Debug)]
pub(in crate::opt) struct State {
    p: Entry,
    names: Vec<(Key, VarId)>,
    wait: Vec<(usize, u32)>,
    due: Vec<Due>,
}

/// A block of each code (`Own.Both.meets`).
type Pair = (JoinPointId, JoinPointId);

/// The pairs of blocks that a comparison stopped at, each with a state that both are entered in: with them Lean's version goes the
/// same way (spec 048 FR8).
#[derive(Default)]
pub(in crate::opt) struct Meets(Vec<(Pair, State)>);

impl std::fmt::Display for Meets {
    /// As `LoopReading.lean` reads it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0.len())?;
        for ((j, l), e) in &self.0 {
            write!(f, " {j} {l}{} {}", e.p, e.names.len())?;
            for (k, u) in &e.names {
                match k {
                    Key::Old(x) => write!(f, " o{x} {u}")?,
                    Key::Obj(r) => write!(f, " r{r} {u}")?,
                    Key::Num(n) => write!(f, " n{n} {u}")?,
                }
            }
            write!(f, " {}", e.wait.len())?;
            e.wait.iter().try_for_each(|(r, i)| write!(f, " {r} {i}"))?;
            write!(f, " {}", e.due.len())?;
            (e.due.iter()).try_for_each(|d| write!(f, " {} {}", d.object, d.n))?;
        }
        Ok(())
    }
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
                objs: Objs::default(),
            },
            names: Vec::new(),
            wait: Vec::new(),
            due: Vec::new(),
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

impl State {
    fn two(&self) -> Two {
        Two {
            p: self.p.state(),
            names: self.names.clone(),
            wait: self.wait.clone(),
            due: self.due.clone(),
        }
    }

    /// Whether what waits is the function's alone, and no opened object is said to keep another alive (`Two.ok`, `Own.quiet`).
    fn quiet(&self) -> bool {
        let opened = |s: usize| self.p.objs[s].opened;
        let lends = |o: &Obj| o.lenders.iter().any(|&l| opened(l));
        self.wait.iter().all(|w| opened(w.0)) && !self.p.objs.iter().any(lends)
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

/// The number that the value `w` is, where it's known (`Own.numOf`).
fn num_of(p: &St, w: Val) -> Option<u64> {
    match w {
        Val::Imm(n) => n,
        Val::Ref(r) => match p.objs[r].tag {
            Some((n, 0)) if p.objs[r].immediate => Some(n.into()),
            _ => None,
        },
        Val::Flag(_) => None,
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
        IrType::Erased | IrType::Void => n == 0,
        _ => false,
    }
}

/// The small numbers that a code boxes: the type each boxed one had.
#[derive(Default)]
struct Boxes<'a>(FxMap<VarId, Option<&'a IrType>>);

impl<'a> Boxes<'a> {
    fn of(b: &'a FnBody) -> Boxes<'a> {
        let mut boxes = Boxes::default();
        boxes.body(b);
        boxes
    }

    fn body(&mut self, b: &'a FnBody) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(x, _, e) => {
                    let of = match e {
                        Expr::Box(t, _) if small(t) => Some(t),
                        _ => None,
                    };
                    // (of a variable that is bound twice nothing is known)
                    let twice = self.0.insert(*x, of).is_some();
                    if twice {
                        self.0.insert(*x, None);
                    }
                }
                Instr::Jdecl(_, _, b) => self.body(b),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            alts.iter().for_each(|a| self.body(alt_body(a)));
        }
    }

    /// The variable whose value `let _ : t := e` has as it is: a small number that is boxed, or a boxed one read back in
    /// the type it had. (Read back in a smaller one it is another number, and the proof knows of no size.)
    fn renamed(&self, t: &IrType, e: &Expr) -> Option<VarId> {
        match e {
            Expr::Box(u, x) if small(u) => Some(*x),
            Expr::Unbox(x) if self.0.get(x) == Some(&Some(t)) => Some(*x),
            _ => None,
        }
    }
}

/// What is known of a value that a `case` asks for (`Own.kindOf`): its constructor's number, its cell's layout, and
/// whether it is an object.
type Asked = (u64, u64, bool);

/// The alternative entered for it (`Own.alternative`).
fn alternative((n, layout, is_ref): Asked, alts: &[Alt]) -> Option<&FnBody> {
    let named = |a: &&Alt| matches!(a, Alt::Ctor(c, _) if u64::from(c.cidx) == n);
    match alts.iter().find(named) {
        Some(Alt::Ctor(c, b)) => (kind(c).1 == layout && c.is_ref() == is_ref).then_some(b),
        _ => alts
            .iter()
            .find(|a| matches!(a, Alt::Default(_)))
            .map(alt_body),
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

/// What the check takes for granted of a function compiled elsewhere (`Own.Granted`): of most nothing.
#[derive(Clone, Copy, Default)]
pub struct Granted {
    /// It runs no code of Lean's, and sees and changes only what it gets to from its arguments (`Own.Local`).
    pub alone: bool,
    /// It looks at no count and takes none back (`Own.Unseeing`).
    pub unseeing: bool,
}

impl Granted {
    /// Of the C function `f`, which the declaration `d` stands for: all of [`CFn`] run alone. But not one whose result
    /// nobody counts, which the proof has another word for, and nothing for a `d` with other types than the function's,
    /// which a C compiler refuses.
    pub fn of(f: CFn, d: &impl Callable) -> Granted {
        let right = c_types::refused(&f.symbol(), d).is_none();
        Granted {
            alone: right && !matches!(f.counts(), Counts::Lends(_)),
            unseeing: right && matches!(f.counts(), Counts::Nothing { .. }),
        }
    }
}

fn no_repeat(ps: &[Param]) -> bool {
    let mut seen = FxSet::default();
    ps.iter().all(|p| seen.insert(p.x))
}

impl Two {
    fn named(&self, k: Key, u: VarId) -> bool {
        self.names.contains(&(k, u))
    }

    /// Whether what `k` says is object `r` (`Own.isRef`): what a variable of the old code holds is known by its own name, too.
    fn is_ref(&self, r: usize, k: Key) -> bool {
        match k {
            Key::Obj(s) => s == r,
            Key::Old(x) => self.p.env.get(&x) == Some(&Val::Ref(r)),
            Key::Num(_) => false,
        }
    }

    /// Whether what `k` says is the number `n` (`Own.isNum`).
    fn is_num(&self, n: u64, k: Key) -> bool {
        match k {
            Key::Num(m) => m == n,
            Key::Obj(s) => num_of(&self.p, Val::Ref(s)) == Some(n),
            Key::Old(x) => (self.p.env.get(&x)).is_some_and(|w| num_of(&self.p, *w) == Some(n)),
        }
    }

    /// Whether the new code's `u` holds the number `n` (`Own.numIs`).
    fn num_is(&self, u: VarId, n: u64) -> bool {
        self.held(u).any(|k| self.is_num(n, k))
    }

    /// Whether `u` holds the value `w` says (`Own.valIs`).
    fn val_is(&self, u: VarId, w: Val) -> bool {
        matches!(w, Val::Ref(r) if self.held(u).any(|k| self.is_ref(r, k)))
            || num_of(&self.p, w).is_some_and(|n| self.num_is(u, n))
    }

    /// Whether the old `x` holds a number for certain (`Own.isNumber`).
    fn is_number(&self, x: VarId) -> bool {
        match self.p.env.get(&x) {
            Some(Val::Ref(r)) => self.p.objs[*r].immediate,
            Some(_) => true,
            None => false,
        }
    }

    /// The kind of the value `w`, if it is known (`Own.kindOf`).
    fn kind_of(&self, w: Val) -> Option<Asked> {
        match w {
            Val::Imm(n) => n.map(|n| (n, 0, false)),
            Val::Ref(r) if self.p.alive(r) => {
                let o = &self.p.objs[r];
                o.tag.map(|k| (k.0.into(), k.1, !o.immediate))
            }
            _ => None,
        }
    }

    /// What the new code's `u` holds, name by name.
    fn held(&self, u: VarId) -> impl Iterator<Item = Key> + '_ {
        self.names.iter().filter(move |n| n.1 == u).map(|n| n.0)
    }

    /// Whether the new code's `u` holds a number for certain (`Own.numberNow`).
    fn number_now(&self, u: VarId) -> bool {
        self.held(u).any(|k| match k {
            Key::Num(_) => true,
            Key::Obj(r) => self.p.objs[r].immediate,
            Key::Old(x) => self.is_number(x),
        })
    }

    /// Whether nothing counts what the new code's `u` holds (`Own.uncountedNow`).
    fn uncounted_now(&self, u: VarId) -> bool {
        self.held(u).any(|k| match k {
            Key::Num(_) => true,
            Key::Obj(r) => uncounted(&self.p, r),
            Key::Old(x) => self.is_number(x),
        })
    }

    /// The kind of what the new code's `u` holds, if it is known (`Own.kindNow`).
    fn kind_now(&self, u: VarId) -> Option<Asked> {
        self.held(u).find_map(|k| match k {
            Key::Num(n) => Some((n, 0, false)),
            Key::Obj(r) => self.kind_of(Val::Ref(r)),
            Key::Old(x) => self.kind_of(*self.p.env.get(&x)?),
        })
    }

    /// Whether the new code's `u` holds an object that is not shared for certain (`Own.aloneNow`).
    fn alone_now(&self, u: VarId) -> bool {
        self.held(u).any(|k| match k {
            Key::Obj(r) => self.p.objs[r].opened && self.p.objs[r].is_object(),
            _ => false,
        })
    }

    /// What field `i` of the new code's `u` is known to hold, unless a store into it waits (`Own.fieldNow`).
    fn field_now(&self, u: VarId, i: u32) -> Option<Val> {
        self.held(u).find_map(|k| match k {
            Key::Obj(r) if !self.wait.contains(&(r, i)) && self.p.alive(r) => {
                self.p.objs[r].slot(i)
            }
            _ => None,
        })
    }

    /// Whether the new code's `u` holds what `k` says of a state whose object `t` is `m[t]` here (`Own.holds`).
    fn holds(&self, m: &[usize], u: VarId, k: Key) -> bool {
        match k {
            Key::Old(x) => {
                self.named(k, u) || self.p.env.get(&x).is_some_and(|w| self.val_is(u, *w))
            }
            Key::Obj(t) => m.get(t).is_some_and(|r| self.val_is(u, Val::Ref(*r))),
            Key::Num(n) => self.num_is(u, n),
        }
    }

    /// What is due of objects that are counted (`Own.dues`).
    fn dues(&self) -> impl Iterator<Item = Due> + '_ {
        let counted = |d: &&Due| d.n != 0 && !uncounted(&self.p, d.object);
        self.due.iter().filter(counted).copied()
    }

    /// Whether `e` tells of this state (`Own.told`, with the `m` of `Own.guessTwo`).
    fn told(&self, e: &State) -> bool {
        let mut numbers = e.names.iter().filter(|n| matches!(n.0, Key::Num(_)));
        let may = may_tell_of(&e.p, &self.p, &[]) == Some(Told::AsItIs);
        if !may || !numbers.all(|&(k, u)| self.holds(&[], u, k)) {
            return false;
        }
        // (what a variable of the new code holds leads to an object, too, and what is due)
        let named = e.names.iter().filter_map(|(k, u)| {
            let Key::Obj(t) = k else { return None };
            let r = self.held(*u).find_map(|k| match k {
                Key::Obj(r) => Some(r),
                Key::Old(x) => match self.p.env.get(&x) {
                    Some(Val::Ref(r)) => Some(*r),
                    _ => None,
                },
                Key::Num(_) => None,
            })?;
            Some((Val::Ref(r), Val::Ref(*t)))
        });
        let dues = self.dues().zip(&e.due);
        let dues = dues.map(|(d, f)| (Val::Ref(d.object), Val::Ref(f.object)));
        let m = guess(&self.p, &e.p, &[], named.chain(dues));
        let waits = |&(r, i): &(usize, u32)| {
            let mut e = e.wait.iter();
            e.any(|&(t, k)| k == i && m.get(t) == Some(&r))
        };
        // (whether one was taken without asking is no word of the proof's: it has to be the same)
        let same_dues = || {
            let mut was: Vec<Due> = self.dues().collect();
            let is = e.due.iter().map(|d| {
                Some(Due {
                    object: *m.get(d.object)?,
                    ..*d
                })
            });
            let Some(mut is) = is.collect::<Option<Vec<Due>>>() else {
                return false;
            };
            was.sort_unstable();
            is.sort_unstable();
            was == is
        };
        entails(&self.p, &e.p, &[], &m)
            && e.names.iter().all(|&(k, u)| self.holds(&m, u, k))
            && self.wait.iter().all(waits)
            && same_dues()
    }

    /// Both heaps are the same: nothing is due, and nothing waits (`Own.sameHeap`).
    fn same_heap(&self) -> bool {
        self.no_due() && self.wait.is_empty()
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

    /// The old `x` is bound to what `y` holds, a number, which has a name then: what a `case` finds out of one variable, it says
    /// of all that hold it (`Own.nameOld`).
    fn rename_old(&mut self, x: VarId, y: VarId) {
        name_it(&mut self.p, y);
        let same = self.names.iter().filter(|n| n.0 == Key::Old(y));
        let more: Vec<_> = same.map(|n| (Key::Old(x), n.1)).collect();
        self.bind_old(x);
        self.names.splice(0..0, more);
        if let Some(w) = self.p.env.get(&y).copied() {
            self.p.bind(x, w);
        }
    }

    /// The new `v` is bound to what `u` holds.
    fn rename_new(&mut self, v: VarId, u: VarId) {
        let more: Vec<_> = self.held(u).map(|k| (k, v)).collect();
        self.names.retain(|n| n.1 != v);
        self.names.splice(0..0, more);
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

/// An unknown number that `x` holds gets a name (`Own.nameIt`).
fn name_it(p: &mut St, x: VarId) {
    if p.env.get(&x) == Some(&Val::Imm(None)) {
        let w = p.push(Obj {
            immediate: true,
            ..Obj::default()
        });
        p.bind(x, w);
    }
}

/// What the check goes by (`Own.Both`).
struct Both<'a> {
    me: &'a Name,
    old: Checker<'a>,
    new: Checker<'a>,
    old_boxes: Boxes<'a>,
    new_boxes: Boxes<'a>,
    granted: &'a dyn Fn(&Name) -> Granted,
    /// What [`Both::granted`] said.
    asked: std::cell::RefCell<FxMap<Name, Granted>>,
    loops: &'a [(JoinPointId, State)],
    /// The free variables of each block of the two, and how often it's jumped to.
    /// The blocks of each code that a jump in them goes back to.
    old_loops: FxSet<JoinPointId>,
    new_loops: FxSet<JoinPointId>,
    old_blocks: Vec<(Vec<VarId>, usize)>,
    new_blocks: Vec<(FxSet<VarId>, usize)>,
    /// Where both were found to jump to a pair of blocks: the two are compared from that state once.
    meets: &'a std::cell::RefCell<Meets>,
    /// Which of these are for a pair.
    met: std::cell::RefCell<FxMap<Pair, Vec<usize>>>,
    /// How many steps are left, and how deep this is ([`DEEPEST`]).
    left: std::cell::Cell<usize>,
    depth: std::cell::Cell<usize>,
}

/// How often each block of `c` is jumped to.
/// The join points of `b` that a jump in their own code goes back to: loops that were put into their caller (spec 046 FR15).
fn gone_back_to(b: &FnBody) -> FxSet<JoinPointId> {
    fn go(b: &FnBody, inside: &mut Vec<JoinPointId>, found: &mut FxSet<JoinPointId>) {
        for i in &b.instrs {
            if let Instr::Jdecl(j, _, jb) = i {
                inside.push(*j);
                go(jb, inside, found);
                inside.pop();
            }
        }
        match &b.term {
            Terminal::Jmp(j, _) if inside.contains(j) => {
                found.insert(*j);
            }
            Terminal::Case { alts, .. } => {
                alts.iter().for_each(|a| go(alt_body(a), inside, found));
            }
            _ => {}
        }
    }
    let mut found = FxSet::default();
    go(b, &mut Vec::new(), &mut found);
    found
}

fn jumps(c: &Checker) -> Vec<usize> {
    fn body(c: &Checker, b: &FnBody, n: &mut [usize]) {
        match &b.term {
            Terminal::Jmp(j, _) => {
                if let Some(b) = c.at.get(j) {
                    n[*b] += 1;
                }
            }
            Terminal::Case { alts, .. } => alts.iter().for_each(|a| body(c, alt_body(a), n)),
            _ => {}
        }
    }
    let mut n = vec![0; c.blocks.len()];
    body(c, c.body, &mut n);
    c.blocks.iter().for_each(|b| body(c, b.body, &mut n));
    n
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

    fn granted(&self, f: &Name) -> Granted {
        *(self.asked.borrow_mut().entry(f.clone())).or_insert_with(|| (self.granted)(f))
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
                        Some((d, _)) => s.p.arg(&d).is_ok_and(|w| s.p.fixed(w)) || s.same_heap(),
                        None => {
                            // (an object it left untouched would be opened again, whatever waited for it)
                            let keeps = || {
                                let sig = self.old.sig(f);
                                sig.is_ok_and(|s| !s.untouched.contains(&true))
                            };
                            s.same_heap()
                                || self.granted(f).unseeing && s.wait.is_empty()
                                || self.granted(f).alone && s.no_due() && keeps()
                        }
                    }
            }
            (Expr::Ap(x, ys), Expr::Ap(u, zs)) => {
                self.is_it(s, *x, *u) && self.args_are(s, ys, zs) && s.same_heap()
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
                    && (*asks || !check || self.is_object(s, *x))
                    && (*persistent || !skips)
            }
            (Instr::Del(x), Instr::Del(v)) => self.is_it(s, *x, *v),
            _ => false,
        }
    }

    /// Whether the old code's `x` is known to be an object: then a count need not ask.
    fn is_object(&self, s: &Two, x: VarId) -> bool {
        matches!(s.p.env.get(&x), Some(Val::Ref(r)) if s.p.objs[*r].is_object())
    }

    fn heads(&self, s: &Two, i: &Instr, js: &[Instr]) -> bool {
        js.first().is_some_and(|j| self.same_instr(s, i, j))
    }

    /// What the new code does alone, while the old is at `is; t`: where it goes on, if it did (`Own.newOnly`). A store that
    /// waited, a count that was due, a number, a jump, and what is known: a field, a kind, an object that is not shared.
    fn new_only<'c>(
        &self,
        s: &mut Two,
        (is, t): Code<'c>,
        (js, u): Code<'c>,
    ) -> Res<Option<Code<'c>>>
    where
        'a: 'c,
    {
        let Some((j, rest)) = js.split_first() else {
            return self.new_end(s, (is, t), u);
        };
        let on = Ok(Some((rest, u)));
        let heads = |s: &Two| is.first().is_some_and(|i| self.heads(s, i, js));
        match j {
            Instr::Jdecl(..) => on,
            Instr::Inc {
                x: v,
                n,
                check,
                persistent,
            } => {
                let k = u64::from(*n);
                let due = s.due.iter().find(|d| {
                    s.named(Key::Obj(d.object), *v) && k <= d.n && !uncounted(&s.p, d.object)
                });
                if let Some(d) = due {
                    let r = d.object;
                    if *persistent || !(*check || d.unasked || s.p.objs[r].is_object()) {
                        return Err("counted without asking what it is".into());
                    }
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
                    s.p.objs[r].once = false;
                    s.after()?;
                    return on;
                }
                // (a number that nothing asks for is taken for an address)
                match *check && s.uncounted_now(*v) {
                    true => on,
                    false => Ok(None),
                }
            }
            Instr::Dec { x: v, check, .. } if *check && s.uncounted_now(*v) => on,
            Instr::Set(v, i, z) => {
                let written = s.wait.iter().position(|&(r, k)| {
                    k == *i
                        && s.named(Key::Obj(r), *v)
                        && (s.p.objs[r].slot(*i)).is_some_and(|w| self.arg_val(s, w, z))
                });
                let Some(w) = written.map(|k| s.wait[k]) else {
                    return Ok(None);
                };
                s.wait.retain(|k| *k != w);
                on
            }
            Instr::Vdecl(v, _, Expr::IsShared(w)) if s.alone_now(*w) => {
                s.bind_new(*v, Key::Num(0));
                on
            }
            Instr::Vdecl(v, t, Expr::Proj(i, w)) if bits(t) == Some(0) && !heads(s) => {
                match s.field_now(*w, *i) {
                    Some(Val::Ref(a)) if is_obj(t) => s.bind_new(*v, Key::Obj(a)),
                    Some(Val::Imm(Some(n))) => s.bind_new(*v, Key::Num(n)),
                    _ => return Ok(None),
                }
                on
            }
            Instr::Vdecl(v, t, e) if let Some(w) = self.new_boxes.renamed(t, e) => {
                if !s.number_now(w) {
                    return Ok(None);
                }
                s.rename_new(*v, w);
                on
            }
            Instr::Vdecl(v, t, e) => {
                let Some(k) = number(t, e).filter(|k| holds(t, *k)) else {
                    return Ok(None);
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
                    return Ok(None);
                }
                s.bind_new(*v, Key::Num(k));
                on
            }
            _ => Ok(None),
        }
    }

    /// [`Both::new_only`] at the end of a block.
    fn new_end<'c>(&self, s: &mut Two, (is, t): Code<'c>, u: &'c Terminal) -> Res<Option<Code<'c>>>
    where
        'a: 'c,
    {
        match u {
            Terminal::Jmp(l, zs) if !self.loops.iter().any(|e| e.0 == *l) => {
                let b = *(self.new.at.get(l)).ok_or("no such block in the new code")?;
                let b = &self.new.blocks[b];
                if zs.len() != b.params.len() {
                    return Err("another number of arguments in the new code".into());
                }
                if !no_repeat(b.params) {
                    return Err("a parameter twice in the new code".into());
                }
                // (a parameter holds what it is given: `Own.Two.given`)
                let mut names = Vec::new();
                for (p, z) in b.params.iter().zip(zs) {
                    match z {
                        Arg::Var(z) if self.new_bits(*z) == self.new_bits(p.x) => {
                            names.extend(s.held(*z).map(|k| (k, p.x)));
                        }
                        Arg::Var(_) => {}
                        Arg::Erased => names.push((Key::Num(0), p.x)),
                    }
                }
                let bound = |n: &(Key, VarId)| b.params.iter().any(|p| n.1 == p.x);
                names.extend(s.names.iter().filter(|n| !bound(n)));
                s.names = names;
                Ok(Some((&b.body.instrs, &b.body.term)))
            }
            Terminal::Case {
                x: v, x_ty, alts, ..
            } if !(is.is_empty() && self.same_case(s, t, &[], u)) => {
                let Some(k) = s.kind_now(*v) else {
                    return Ok(None);
                };
                // (the generator tests no `object` for a number, and takes a `tagged` value for one)
                let is_ref = k.2;
                if matches!(
                    (x_ty, is_ref),
                    (IrType::Object, false) | (IrType::Tagged, true)
                ) {
                    return Err(format!("a case takes x_{v} for {x_ty}, and it is not"));
                }
                Ok(alternative(k, alts).map(|b| (&b.instrs[..], &b.term)))
            }
            _ => Ok(None),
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
    fn old_only<'c>(
        &self,
        s: &mut Two,
        (js, u): Code<'c>,
        (is, t): Code<'c>,
    ) -> Res<Option<Code<'c>>>
    where
        'a: 'c,
    {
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
            Instr::Del(x) => match s.is_number(*x) && !self.heads(s, i, js) {
                true => on,
                false => Ok(None),
            },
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
            Instr::Vdecl(x, t, e) if let Some(y) = self.old_boxes.renamed(t, e) => {
                if !s.is_number(y) {
                    return Ok(None);
                }
                s.rename_old(*x, y);
                on
            }
            // (the old code has counted it, and the new one not yet: it's shared)
            Instr::Vdecl(x, _, Expr::IsShared(y))
                if let Some(&Val::Ref(r)) = s.p.env.get(y)
                    && !(s.p.objs[r].opened && s.apart(r))
                    && s.due.iter().any(|d| d.object == r && d.n != 0)
                    && s.p.alive(r)
                    && s.p.objs[r].is_object() =>
            {
                s.p.bind(*x, Val::Imm(Some(1)));
                s.bind_old(*x);
                on
            }
            Instr::Vdecl(x, t, e) => {
                let known = match e {
                    Expr::Proj(k, y) => match s.p.env.get(y) {
                        Some(Val::Ref(r)) => match s.p.objs[*r].slot(*k) {
                            Some(Val::Ref(_) | Val::Imm(_)) => is_obj(t) && !self.heads(s, i, js),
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
                    _ => number(t, e).is_some() && !self.heads(s, i, js),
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
    fn old_end<'c>(&self, s: &mut Two, (js, u): Code<'c>, t: &'c Terminal) -> Res<Option<Code<'c>>>
    where
        'a: 'c,
    {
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
                let known = s.p.env.get(x).and_then(|w| s.kind_of(*w));
                let b = known.and_then(|k| alternative(k, alts));
                Ok(b.map(|b| (&b.instrs[..], &b.term)))
            }
            _ => Ok(None),
        }
    }

    /// Whether the new code stores next what is there already, into an object that is the function's alone (`Own.stored`).
    fn stored(&self, s: &Two, js: &[Instr]) -> bool {
        let Some(Instr::Set(v, i, z)) = js.first() else {
            return false;
        };
        s.held(*v).any(|k| match k {
            Key::Obj(r) => {
                let o = &s.p.objs[r];
                o.opened && o.slot(*i).is_some_and(|w| self.arg_val(s, w, z))
            }
            _ => false,
        })
    }

    /// The old code's `x`, if it is a number's cell that is there (`Own.aBox`).
    fn a_box(&self, s: &Two, x: VarId) -> Option<usize> {
        match s.p.env.get(&x) {
            Some(Val::Ref(r)) if s.p.objs[*r].boxed.is_some() && s.p.alive(*r) => Some(*r),
            _ => None,
        }
    }

    /// Whether `i` looks at no object, so that it may as well come before the release of `x` (`Own.plain`).
    fn plain(&self, s: &Two, x: VarId, i: &Instr) -> bool {
        let Instr::Vdecl(z, t, e) = i else {
            return false;
        };
        *z != x
            && match e {
                Expr::Fap(f, ys) if !ys.is_empty() => {
                    let object = |g: &Sig| is_obj(&g.ret) || g.params.iter().any(|p| is_obj(&p.ty));
                    self.granted(f).unseeing && self.old.sig(f).is_ok_and(|g| !object(&g))
                }
                _ => {
                    let same = self.old_boxes.renamed(t, e);
                    number(t, e).is_some() || same.is_some_and(|y| s.is_number(y))
                }
            }
    }

    /// The old code with the release of a number's cell, which it begins with, one instruction later (`Own.later`).
    fn later(&self, s: &Two, (is, t): Code) -> Option<FnBody> {
        let (free @ Instr::Dec { x, n: 1, .. }, rest) = is.split_first()? else {
            return None;
        };
        self.a_box(s, *x)?;
        match (rest, t) {
            ([i, rest @ ..], _) if self.plain(s, *x, i) => Some(FnBody {
                instrs: [&[i.clone(), free.clone()], rest].concat(),
                term: t.clone(),
            }),
            (
                [],
                Terminal::Case {
                    tid,
                    x: v,
                    x_ty,
                    alts,
                },
            ) if s.is_number(*v) => {
                let mut alts = alts.clone();
                for Alt::Ctor(_, b) | Alt::Default(b) in &mut alts {
                    b.instrs.insert(0, free.clone());
                }
                let (tid, x, x_ty) = (tid.clone(), *v, x_ty.clone());
                Some(FnBody {
                    instrs: Vec::new(),
                    term: Terminal::Case { tid, x, x_ty, alts },
                })
            }
            _ => None,
        }
    }

    /// The new code asks whether a number's cell is shared that the old one gives up here: which cell, and the variable for the
    /// answer (`Own.asks`).
    fn asks(&self, s: &Two, is: &[Instr], js: &[Instr]) -> Option<(usize, VarId)> {
        let (Instr::Dec { x, n: 1, .. }, Instr::Vdecl(v, _, Expr::IsShared(u))) =
            (is.first()?, js.first()?)
        else {
            return None;
        };
        let r = self.a_box(s, *x)?;
        let o = &s.p.objs[r];
        (self.is_it(s, *x, *u) && !o.opened && o.own > 0).then_some((r, *v))
    }

    /// The old code gives a cell up and makes another one for a number, and the new one writes the number into the cell, which is
    /// the function's alone (`Own.rewritten`): whether they do, and how many instructions of each that is.
    fn rewritten(&self, s: &mut Two, is: &[Instr], js: &[Instr]) -> Res<Option<(usize, usize)>> {
        let (
            [
                Instr::Dec { x, n: 1, .. },
                Instr::Vdecl(y, o, Expr::Box(t, v)),
                ..,
            ],
            [Instr::SSet(u, 0, 0, w, to), ..],
        ) = (is, js)
        else {
            return Ok(None);
        };
        let Some(&Val::Ref(r)) = s.p.env.get(x) else {
            return Ok(None);
        };
        let cell = !small(t) && s.p.objs[r].opened && s.p.objs[r].boxed == Some(cell_of(t));
        let same = to == t && self.is_it(s, *x, *u) && self.is_it(s, *v, *w);
        if !(cell && s.apart(r) && same && is_obj(o)) {
            return Ok(None);
        }
        s.p.bind(*y, Val::Ref(r));
        s.after()?;
        s.bind_old(*y);
        s.names.insert(0, (Key::Obj(r), *u));
        Ok(Some((2, 1)))
    }

    /// The old code makes a cell for a number, reads it back and gives the cell up, and the new one makes none (`Own.unneeded`). The old
    /// code without the first of these steps, or with the making of the cell one instruction later. A cell given up as soon as it's
    /// made is gone: whatever names it later is refused.
    fn unneeded(&self, s: &mut Two, (is, t): Code) -> Option<FnBody> {
        let (make @ Instr::Vdecl(x, o, Expr::Box(u, v)), [i, rest @ ..]) = is.split_first()? else {
            return None;
        };
        if small(u) || !is_obj(o) || x == v || !s.is_number(*v) {
            return None;
        }
        let first = match i {
            Instr::Dec { x: y, n: 1, .. } if y == x => {
                s.p.unbind(*x);
                s.bind_old(*x);
                Vec::new()
            }
            Instr::Vdecl(z, t, e) if z != x && z != v => {
                if matches!(e, Expr::Unbox(y) if y == x) {
                    if t != u {
                        return None;
                    }
                    s.rename_old(*z, *v);
                    vec![make.clone()]
                } else {
                    let mut names_it = false;
                    i.clone().each_use(&mut |y| names_it |= *y == Arg::Var(*x));
                    if names_it || !self.plain(s, *x, i) {
                        return None;
                    }
                    vec![i.clone(), make.clone()]
                }
            }
            _ => return None,
        };
        Some(FnBody {
            instrs: [&first, rest].concat(),
            term: t.clone(),
        })
    }

    /// Both jump: whether the two blocks are compared, or will be, from a state that tells of this one (`Own.met`).
    fn met(&self, s: &Two, (is, t): Code, (js, u): Code) -> Res<bool> {
        let (Terminal::Jmp(j, _), Terminal::Jmp(l, _)) = (t, u) else {
            return Ok(false);
        };
        let (Some(b), Some(d)) = (self.old.at.get(j), self.new.at.get(l)) else {
            return Ok(false);
        };
        let often = self.old_blocks[*b].1 > 1 || self.new_blocks[*d].1 > 1;
        if !(is.is_empty() && js.is_empty() && often) {
            return Ok(false);
        }
        let mut s = s.clone();
        let Some(new) = self.new_end(&mut s, (is, t), u)? else {
            return Ok(false);
        };
        if self.old_end(&mut s, new, t)?.is_none() {
            return Ok(false);
        }
        let (mut met, mut meets) = (self.met.borrow_mut(), self.meets.borrow_mut());
        let of = met.entry((*j, *l)).or_default();
        if of.iter().rev().any(|&k| s.told(&meets.0[k].1)) {
            return Ok(true);
        }
        // (which states these are is not proved, and need not be; one more is kept only where there's room)
        let again = || match self.old_loops.contains(j) || self.new_loops.contains(l) {
            true => Err("a loop that goes round in too many states".into()),
            false => Ok(false),
        };
        if of.len() == MAX_MEETS {
            return again();
        }
        let e = self.state_at(&s, *b, *d);
        if !e.quiet() || !s.told(&e) {
            return again();
        }
        of.push(meets.0.len());
        meets.0.push(((*j, *l), e));
        Ok(true)
    }

    /// `s`, as far as the block `b` of the old code and the block `d` of the new one can tell.
    fn state_at(&self, s: &Two, b: usize, d: usize) -> State {
        let of = |ps: &'a [Param]| ps.iter().map(|p| p.x);
        let keep = of(self.old.blocks[b].params).chain(self.old_blocks[b].0.iter().copied());
        let known: FxSet<VarId> = keep.clone().collect();
        let used = |u: VarId| {
            self.new_blocks[d].0.contains(&u) || of(self.new.blocks[d].params).any(|p| p == u)
        };
        let mut names: Vec<(Key, VarId)> = Vec::new();
        for &(k, u) in &s.names {
            // (what `u` holds may be a variable's that the old code's block doesn't know)
            let k = match k {
                Key::Old(x) if !known.contains(&x) => match s.p.env.get(&x) {
                    Some(Val::Imm(Some(n))) => Key::Num(*n),
                    Some(Val::Ref(r)) => Key::Obj(*r),
                    _ => continue,
                },
                k => k,
            };
            if used(u) && !names.contains(&(k, u)) {
                names.push((k, u));
            }
        }
        let mut due: Vec<Due> = s.dues().collect();
        let mut wait = s.wait.clone();
        let mut more: Vec<usize> = names
            .iter()
            .filter_map(|n| match n.0 {
                Key::Obj(r) => Some(r),
                _ => None,
            })
            .collect();
        more.extend(wait.iter().map(|w| w.0));
        more.extend(due.iter().map(|d| d.object));
        let (mut p, num) = norm_with(&s.p, held(&s.p, keep).collect(), &more);
        if !self.old.asks_for_once() {
            p.forget_once();
        }
        let num = |r: usize| num[r].expect("what is asked for is numbered");
        for n in &mut names {
            if let Key::Obj(r) = &mut n.0 {
                *r = num(*r);
            }
        }
        wait.iter_mut().for_each(|w| w.0 = num(w.0));
        due.iter_mut().for_each(|d| d.object = num(d.object));
        State {
            p,
            names,
            wait,
            due,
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
            s.p.objs[a].once = false;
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
        let same = s.names.iter().filter(|k| s.is_ref(a, k.0));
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
        // (what the variables hold is still asked of `s1`)
        let mut there = s1.p.clone();
        there.env.clear();
        there.flags.clear();
        for (p, w) in self.old.params.iter().zip(ws) {
            there.bind(p.x, w);
        }
        let numbers = vs.len() == self.old.params.len()
            && (self.old.params.iter().zip(&vs)).all(|(p, w)| {
                is_obj(&p.ty) || !matches!(w, Val::Ref(r) if !s.p.objs[*r].immediate)
            });
        let m = guess(&there, &e.p, &[], std::iter::empty());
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
            && entails(&there, &e.p, &[], &m)
            && e.names.iter().all(stands)
            && s.wait.iter().all(expected)
        {
            Ok(())
        } else {
            Err("not in the loop's state".into())
        }
    }

    /// The old code calls itself last, and the new one jumps: where to, what the call gives, and what the jump does
    /// (`Own.loopCall`).
    fn loop_call<'c>(
        &self,
        (is, t): Code<'c>,
        (js, u): Code<'c>,
    ) -> Option<(JoinPointId, &'c [Arg], &'c [Arg])> {
        match (is, t, js, u) {
            (
                [Instr::Vdecl(x, o, Expr::Fap(f, ys))],
                Terminal::Ret(Arg::Var(y)),
                [],
                Terminal::Jmp(l, zs),
                // (an inlined one gives a `tobj` where the function returns an `obj`)
            ) if f == self.me && !ys.is_empty() && x == y && is_obj(o) == is_obj(self.old.ret) => {
                Some((*l, ys, zs))
            }
            _ => None,
        }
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
                if self.old_bits(*x) == Some(0) {
                    name_it(&mut s.p, *x);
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
                if !s.due.iter().all(|d| d.n == 0 || s.p.alive(d.object)) {
                    return Err("a count is due of what may have been freed".into());
                }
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
    fn both<'c>(&self, s: Two, old: Code<'c>, new: Code<'c>) -> Res<()>
    where
        'a: 'c,
    {
        let depth = self.depth.get();
        if depth == DEEPEST {
            return Err("too deep".into());
        }
        self.depth.set(depth + 1);
        let said = self.both_within(s, old, new);
        self.depth.set(depth);
        said
    }

    fn both_within<'c>(
        &self,
        mut s: Two,
        (mut is, mut t): Code<'c>,
        (mut js, mut u): Code<'c>,
    ) -> Res<()>
    where
        'a: 'c,
    {
        loop {
            self.spend()?;
            if self.met(&s, (is, t), (js, u))? {
                return Ok(());
            }
            // (the new code has got to a jump first: it waits there for the old one)
            let jumps =
                |is: &[Instr], t: &Terminal| is.is_empty() && matches!(t, Terminal::Jmp(..));
            if jumps(js, u)
                && !jumps(is, t)
                && let Some(on) = self.old_only(&mut s, (js, u), (is, t))?
            {
                (is, t) = on;
                continue;
            }
            if let Some(on) = self.new_only(&mut s, (is, t), (js, u))? {
                (js, u) = on;
                continue;
            }
            if let Some(on) = self.old_only(&mut s, (js, u), (is, t))? {
                (is, t) = on;
                continue;
            }
            if let Some((l, ys, zs)) = self.loop_call((is, t), (js, u)) {
                return self.loop_to(&s, l, ys, zs);
            }
            if let Some((i, j)) = self.rewritten(&mut s, is, js)? {
                (is, js) = (&is[i..], &js[j..]);
                continue;
            }
            if let Some((r, v)) = self.asks(&s, is, js) {
                js = &js[1..];
                let mut alone = s.clone();
                alone.p.open(r);
                alone.after()?;
                alone.bind_new(v, Key::Num(0));
                self.both(alone, (is, t), (js, u))?;
                s.bind_new(v, Key::Num(1));
                continue;
            }
            // (what comes last: what neither code would do by itself)
            if !is.first().is_some_and(|i| self.heads(&s, i, js)) {
                if let Some(b) = self.later(&s, (is, t)) {
                    return self.both(s, (&b.instrs, &b.term), (js, u));
                }
                if self.stored(&s, js) {
                    js = &js[1..];
                    continue;
                }
                if let Some(b) = self.unneeded(&mut s, (is, t)) {
                    return self.both(s, (&b.instrs, &b.term), (js, u));
                }
            }
            match (is, js) {
                ([i, is1 @ ..], [j, js1 @ ..]) => {
                    self.same_step(&mut s, i, j)?;
                    (is, js) = (is1, js1);
                }
                ([], []) => return self.ends(s, t, u),
                _ => return Err("one code ends first".into()),
            }
        }
    }

    /// One step more.
    fn spend(&self) -> Res<()> {
        self.left
            .set(self.left.get().checked_sub(1).ok_or("too long")?);
        Ok(())
    }

    fn ends(&self, s: Two, t: &Terminal, u: &Terminal) -> Res<()> {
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
                    self.spend()?;
                    if let Some(p) = self.old.enter(s.p.clone(), *x, w, &names, a)? {
                        let mut s = Two { p, ..s.clone() };
                        s.after()?;
                        let (a, b) = (alt_body(a), alt_body(b));
                        self.both(s, (&a.instrs, &a.term), (&b.instrs, &b.term))?;
                    }
                }
                Ok(())
            }
            (Terminal::Unreachable, Terminal::Unreachable) => Ok(()),
            _ => Err("another end".into()),
        }
    }
}

/// Whether `new` does what `old` does, `loops` being the state each copy of its loop is for, if it has any. `sigs` as for
/// [`certify`]; `granted`: what is taken for granted of a function that is called.
pub(in crate::opt) fn same_code(
    old: &Decl,
    new: &Decl,
    loops: &[(JoinPointId, State)],
    sigs: &Sigs,
    granted: &dyn Fn(&Name) -> Granted,
) -> Result<(), String> {
    compared(old, new, loops, sigs, granted).0
}

/// [`same_code`], and the pairs of blocks where it stopped, for Lean's version.
pub(in crate::opt) fn compared(
    old: &Decl,
    new: &Decl,
    loops: &[(JoinPointId, State)],
    sigs: &Sigs,
    granted: &dyn Fn(&Name) -> Granted,
) -> (Result<(), String>, Meets) {
    let meets = Default::default();
    let said = compare(old, new, loops, sigs, granted, &meets);
    (said, meets.into_inner())
}

fn compare(
    old: &Decl,
    new: &Decl,
    loops: &[(JoinPointId, State)],
    sigs: &Sigs,
    granted: &dyn Fn(&Name) -> Granted,
    meets: &std::cell::RefCell<Meets>,
) -> Res<()> {
    let (params, ty) = (old.params(), old.result_type());
    if new.params() != params || new.result_type() != ty || !no_repeat(params) {
        return Err("another signature".into());
    }
    // (the check says no to an object in the frame)
    let (frame, none) = (InFrame::default(), FxSet::default());
    let me = sigs(old.name());
    let (untouched, held) = me.map_or(Default::default(), |s| {
        (s.untouched.clone(), s.held.clone())
    });
    let (was, is) = (
        Checker::new(old, &frame, sigs, Second::Are(&none))?,
        Checker::new(new, &frame, sigs, Second::Are(&none))?,
    );
    let c = Both {
        me: old.name(),
        old_boxes: Boxes::of(was.body),
        new_boxes: Boxes::of(is.body),
        old_loops: gone_back_to(was.body),
        new_loops: gone_back_to(is.body),
        old_blocks: was.frees(true).into_iter().zip(jumps(&was)).collect(),
        new_blocks: (is.frees(true).into_iter())
            .map(|f| f.into_iter().collect())
            .zip(jumps(&is))
            .collect(),
        meets,
        met: Default::default(),
        old: was,
        new: is,
        granted,
        asked: Default::default(),
        loops,
        left: REACH.into(),
        depth: 0.into(),
    };
    let code = (&c.old.body.instrs[..], &c.old.body.term);
    let p = start(params, &untouched, &held);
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
    c.both(s, code, new)?;
    for (l, e) in loops {
        let b = (c.new.blocks.iter().find(|b| b.j == *l)).ok_or("no such block")?;
        if !(no_repeat(b.params) && e.due.is_empty() && e.quiet()) {
            return Err("no state to be in at a jump".into());
        }
        c.left.set(REACH);
        c.both(e.two(), code, (&b.body.instrs, &b.body.term))?;
    }
    for k in 0.. {
        let Some(((j, l), e)) = meets.borrow().0.get(k).cloned() else {
            break;
        };
        let (b, d) = (c.old.block(j)?.body, c.new.block(l)?.body);
        c.left.set(REACH);
        c.both(e.two(), (&b.instrs, &b.term), (&d.instrs, &d.term))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{DeclInfo, LitObj, Nat};
    use IrType::{Object, TObject, Tagged, UInt8, UInt16, UInt32, UInt64, USize};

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
    /// Lean's; they own no argument but `C.take`, and `C.element` reads an element of an array. Those of `N` and `M` make a
    /// number of a number, and those of `N` look at nothing else.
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
            let number = f.starts_with("N.") || f.starts_with("M.");
            let is_word = number || f.starts_with("B.");
            let ty = match is_word {
                true if number => UInt64,
                true => UInt8,
                false => TObject,
            };
            let borrow = !number && f != "C.take";
            Some(Rc::new(Sig {
                params: takes.map(|x| param(x, borrow, ty.clone())).collect(),
                untouched: Vec::new(),
                c: false,
                ret: ty,
                held: Vec::new(),
                held_ret: false,
                element: element.then_some(Element {
                    array: 1,
                    default: None,
                }),
                on_array: None,
                c_fn: None,
                counted: false,
            }))
        };
        let granted = |f: &Name| Granted {
            alone: f.to_string().starts_with("C."),
            unseeing: f.to_string().starts_with("N."),
        };
        let [old, new] = [old, new].map(|b| function(params, ty.clone(), b.clone()));
        same_code(&old, &new, loops, &sigs, &granted)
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
        // (what is read is given back, since a value read too early that nothing uses is no matter; and both make a text after
        // the old code's store, which waits then)
        let stored = |first: &[Instr]| {
            let is = [
                &[field(4), dec(4, true)],
                first,
                &[inc(5, true), dec(1, false)],
            ]
            .concat();
            alone(&is, 5)
        };
        let read_after = stored(&[store.clone(), text(6, "a"), field(5), dec(6, false)]);
        // (the new code counts later: the old one's reference is due when it asks)
        let asked = |is: [Instr; 3]| {
            let is = [&is[..], &[dec(1, false), dec(6, false)]].concat();
            case(&[shared(3)], 3, UInt8, [ret(&is, 5), ret(&[], 3)])
        };
        let answered = |n| asked([number(5, UInt8, n), text(6, "a"), inc(1, false)]);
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
                old: read_after.clone(),
                right: read_after,
                wrong: stored(&[text(6, "a"), field(5), store, dec(6, false)]),
                why: "different instructions",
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
                old: asked([inc(1, false), shared(5), text(6, "a")]),
                right: answered(1),
                wrong: answered(0),
                why: "another result",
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
                why: "different instructions",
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

    /// spec 048 FR8: a number's cell that the old code gives up and makes again is written again in the new one, if it's asked
    /// whether anything else has it, with the same number, and only where it's known to be such a cell; the release may come later
    /// by what looks at no object. (Which cell, which number and which answer damaged copies ask, too; but none has another type.)
    #[test]
    fn a_number_s_cell_is_written_again() {
        let params = [
            param(1, false, TObject),
            param(2, false, UInt64),
            param(8, false, UInt8),
            param(9, false, TObject),
        ];
        let read = |ty| Instr::Vdecl(3, ty, Expr::Unbox(1));
        let boxed = |x, v| Instr::Vdecl(x, Object, Expr::Box(UInt64, v));
        let store = |v, ty| Instr::SSet(1, 0, 0, v, ty);
        let asked = |alone: FnBody, v| {
            let made = ret(&[dec(1, true), boxed(6, v)], 6);
            case(
                &[Instr::Vdecl(4, UInt8, Expr::IsShared(1))],
                4,
                UInt8,
                [alone, made],
            )
        };
        let after = |is: &[Instr], b: FnBody| body(&[is, &b.instrs].concat(), b.term);
        let old = |ty| after(&[read(ty), dec(1, true)], ret(&[boxed(5, 2)], 5));
        let new = |ty, v, to| after(&[read(ty)], asked(ret(&[store(v, to)], 1), 2));
        let next = |x, f| call(x, UInt64, f, &[2]);
        let later = |f| {
            after(
                &[read(UInt64), dec(1, true), next(7, f)],
                ret(&[boxed(5, 7)], 5),
            )
        };
        let sooner = |f| {
            after(
                &[read(UInt64), next(7, f)],
                asked(ret(&[store(7, UInt64)], 1), 7),
            )
        };
        let by_case = |first: &[Instr], a: FnBody, b: FnBody| case(first, 8, UInt8, [a, b]);
        let kept = |is: &[Instr]| ret(&[is, &[inc(9, true)]].concat(), 9);
        // (known to be the function's alone, and then written into: its tag)
        let tagged = |is: &[Instr], x| {
            let shared = Instr::Vdecl(4, UInt8, Expr::IsShared(1));
            let is = [&[Instr::SetTag(1, 1)], is].concat();
            case(
                &[read(UInt64), shared],
                4,
                UInt8,
                [ret(&is, x), ret(&[], 1)],
            )
        };
        // (a block that two jumps give a cell each; of `x_9` nothing is known)
        let joined = |given: [VarId; 2], b: FnBody| {
            let block = Instr::Jdecl(3, vec![param(1, false, TObject)], b);
            let jump = |x| {
                let is = [read(UInt64), dec(if x == 1 { 9 } else { 1 }, true)];
                body(&is, Terminal::Jmp(3, vec![Arg::Var(x)]))
            };
            by_case(&[block], jump(given[0]), jump(given[1]))
        };
        let given_up = ret(&[dec(1, true), boxed(5, 2)], 5);
        let taken = asked(ret(&[store(2, UInt64)], 1), 2);
        let refused = Err("different instructions".to_string());
        for (what, old, new, says) in [
            (
                "a cell given by each of two jumps",
                joined([1, 1], given_up.clone()),
                joined([1, 1], taken.clone()),
                Ok(()),
            ),
            (
                "by one of them alone",
                joined([1, 9], given_up),
                joined([1, 9], taken),
                refused.clone(),
            ),
            (
                "a small number read back",
                old(UInt8),
                new(UInt8, 2, UInt64),
                refused.clone(),
            ),
            (
                "another object written into",
                old(UInt64),
                after(
                    &[read(UInt64)],
                    asked(ret(&[Instr::SSet(9, 0, 0, 2, UInt64)], 9), 2),
                ),
                refused.clone(),
            ),
            (
                "another tag since",
                tagged(&[dec(1, false), boxed(5, 2)], 5),
                tagged(&[store(2, UInt64)], 1),
                refused.clone(),
            ),
            (
                "only a number's cell is given up later",
                ret(&[dec(1, true), next(7, "N.next"), boxed(5, 7)], 5),
                ret(&[next(7, "N.next"), dec(1, true), boxed(5, 7)], 5),
                refused.clone(),
            ),
            ("written again", old(UInt64), new(UInt64, 2, UInt64), Ok(())),
            (
                "with another number",
                old(UInt64),
                new(UInt64, 3, UInt64),
                refused.clone(),
            ),
            (
                "as another type",
                old(UInt64),
                new(UInt64, 2, IrType::Float),
                refused.clone(),
            ),
            (
                "a cell of another size",
                old(IrType::Float32),
                new(IrType::Float32, 2, UInt64),
                refused.clone(),
            ),
            (
                "no question whether it's shared",
                old(UInt64),
                ret(&[read(UInt64), store(2, UInt64)], 1),
                refused.clone(),
            ),
            (
                "it may be a tagged scalar",
                after(&[dec(1, true)], ret(&[boxed(5, 2)], 5)),
                asked(ret(&[store(2, UInt64)], 1), 2),
                refused.clone(),
            ),
            (
                "arithmetic between",
                later("N.next"),
                sooner("N.next"),
                Ok(()),
            ),
            (
                "a function that may look at the heap",
                later("M.next"),
                sooner("M.next"),
                refused.clone(),
            ),
            (
                "a case between",
                by_case(
                    &[read(UInt64), dec(1, true)],
                    ret(&[boxed(5, 2)], 5),
                    kept(&[]),
                ),
                by_case(
                    &[read(UInt64)],
                    asked(ret(&[store(2, UInt64)], 1), 2),
                    kept(&[dec(1, true)]),
                ),
                Ok(()),
            ),
        ] {
            assert_eq!(check(&params, TObject, &old, &new, &[]), says, "{what}");
        }
    }

    /// spec 048 FR8, GitHub #61: a number that the old code writes is written, though the same number was read from there before: a wider one
    /// has been written over it since. (The pass that left it out went by the place alone.)
    #[test]
    fn a_number_that_a_wider_one_lies_over_is_written_again() {
        let made = |cidx| CtorInfo {
            ssize: 2,
            ..ctor(cidx, 0)
        };
        let params = [param(1, false, Object), param(2, false, UInt16)];
        let first = [
            Instr::Vdecl(3, UInt8, Expr::SProj(0, 1, 1)),
            Instr::Vdecl(4, UInt8, Expr::IsShared(1)),
        ];
        let over = [
            Instr::SetTag(1, 1),
            Instr::SSet(1, 0, 0, 2, UInt16),
            number(5, UInt8, 0),
            Instr::SetTag(1, 0),
            Instr::SSet(1, 0, 0, 5, UInt8),
        ];
        let again = Instr::SSet(1, 0, 1, 3, UInt8);
        let roundtrip = |is: &[Instr]| {
            let of_bytes = case(&first, 4, UInt8, [ret(is, 1), ret(&[], 1)]);
            let alts = vec![Alt::Ctor(made(0), of_bytes), Alt::Default(ret(&[], 1))];
            let on = Terminal::Case {
                tid: Name::from_dotted("T").into(),
                x: 1,
                x_ty: Object,
                alts,
            };
            body(&[], on)
        };
        let old = roundtrip(&[&over[..], &[again]].concat());
        assert_eq!(check(&params, Object, &old, &old, &[]), Ok(()));
        let without = check(&params, Object, &old, &roundtrip(&over), &[]);
        assert_eq!(without, Err("one code ends first".to_string()));
    }

    /// spec 048 FR8: a cell that the old code makes, reads back and gives up needn't be made. It has to be given up, to be read in the
    /// type it was made of, and nothing may name it later.
    #[test]
    fn a_number_s_cell_that_nobody_needs_is_not_made() {
        let params = [param(1, false, TObject), param(2, false, UInt64)];
        let boxed = Instr::Vdecl(5, Object, Expr::Box(UInt64, 2));
        let read = |ty| Instr::Vdecl(6, ty, Expr::Unbox(5));
        let next = |f| call(7, UInt64, f, &[2]);
        let of = |ty: IrType, old: FnBody, new: FnBody| check(&params, ty, &old, &new, &[]);
        let given = |is: &[Instr], x| ret(&[&[boxed.clone()], is, &[dec(5, false)]].concat(), x);
        assert_eq!(of(UInt64, given(&[read(UInt64)], 6), ret(&[], 2)), Ok(()));
        let between = |f| [next(f), read(UInt64)];
        assert_eq!(
            of(
                UInt64,
                given(&between("N.next"), 7),
                ret(&[next("N.next")], 7)
            ),
            Ok(())
        );
        for (what, old, new) in [
            (
                "another number",
                given(&[read(UInt64)], 6),
                ret(&[number(8, UInt64, 1)], 8),
            ),
            ("another type", given(&[read(USize)], 6), ret(&[], 2)),
            (
                "still there",
                ret(&[boxed.clone(), read(UInt64)], 6),
                ret(&[], 2),
            ),
            (
                "looked at",
                given(&between("M.next"), 7),
                ret(&[next("M.next")], 7),
            ),
        ] {
            assert!(of(UInt64, old, new).is_err(), "{what}");
        }
        let used = [dec(5, false), inc(5, false)];
        assert_eq!(
            of(
                TObject,
                ret(&[&[boxed.clone()], &used[..]].concat(), 1),
                ret(&[], 1)
            ),
            Err("nothing there".into())
        );
    }

    /// spec 048 FR8: the new code may store what a field of an object that's the function's alone holds already, and nothing else. And
    /// what a `case` says of a variable, it says of each that holds the same number.
    #[test]
    fn what_is_there_already_may_be_stored_and_what_is_known_goes_with_the_number() {
        let params = [param(1, false, Object), param(2, false, TObject)];
        let first = [
            Instr::Vdecl(4, TObject, Expr::Proj(0, 1)),
            Instr::Vdecl(3, UInt8, Expr::IsShared(1)),
        ];
        let stored = |is: &[Instr]| case(&first, 3, UInt8, [ret(is, 1), ret(&[], 1)]);
        let store = |x| Instr::Set(1, 0, Arg::Var(x));
        let of = |new: &FnBody| check(&params, Object, &stored(&[]), new, &[]);
        assert_eq!(of(&stored(&[store(4)])), Ok(()));
        assert_eq!(of(&stored(&[store(2)])), Err("one code ends first".into()));
        // (something else may have the object)
        let plain = |is: &[Instr]| ret(&[&first[..1], is].concat(), 1);
        let said = check(&params, Object, &plain(&[]), &plain(&[store(4)]), &[]);
        assert_eq!(said, Err("one code ends first".into()));
        let params = [param(1, false, UInt8)];
        let old = [
            Instr::Vdecl(2, Tagged, Expr::Box(UInt8, 1)),
            Instr::Vdecl(3, UInt8, Expr::Unbox(2)),
        ];
        let old = case(&old, 3, UInt8, [ret(&[], 1), ret(&[], 1)]);
        let new = |a, b| {
            let says = |n| ret(&[number(4, UInt8, n)], 4);
            case(&[], 1, UInt8, [says(a), says(b)])
        };
        let of = |a, b| check(&params, UInt8, &old, &new(a, b), &[]);
        assert_eq!(of(0, 1), Ok(()));
        assert_eq!(of(1, 0), Err("another result".into()));
        // (a number that nobody has named: what a field was given is what the variable holds, by whichever name)
        let boxed = |x| Instr::Vdecl(x, Tagged, Expr::Box(UInt8, 1));
        let put = |y| Instr::Vdecl(5, Object, Expr::Ctor(ctor(0, 1), vec![Arg::Var(y)]));
        let read = Instr::Vdecl(6, TObject, Expr::Proj(0, 5));
        let old = ret(&[boxed(3), put(3), read, dec(5, false)], 6);
        let new = |x| {
            let is = [boxed(7), put(7), dec(5, false), number(8, Tagged, 0)];
            ret(&is, x)
        };
        let of = |x| check(&params, TObject, &old, &new(x), &[]);
        assert_eq!(of(7), Ok(()));
        assert_eq!(of(8), Err("another result".into()));
    }

    /// spec 048 FR8, spec 046 FR15: a loop of both codes is compared once for each state that it goes round in: where that is one of
    /// those it was in before, or tells of one, there's nothing more to compare. One whose states have no end, as each turn puts what it
    /// has into one more object, is refused. (Followed for as long as there are steps left, it ran out of the thread's stack first.)
    #[test]
    fn a_loop_is_compared_until_it_goes_round_in_no_new_state() {
        // block 1 (x) := case n of 0 => ret x | 1 => `turn`; jmp 1 (4)
        let of = |turn: &[Instr]| {
            let end = ret(&[], 3);
            let again = body(turn, Terminal::Jmp(1, vec![Arg::Var(4)]));
            let block = Instr::Jdecl(
                1,
                vec![param(3, false, TObject)],
                case(&[], 2, UInt8, [end, again]),
            );
            body(&[block], Terminal::Jmp(1, vec![Arg::Var(1)]))
        };
        let params = [param(1, false, TObject), param(2, false, UInt8)];
        let same = |b: &FnBody| check(&params, TObject, b, b, &[]);
        let taken = of(&[call(4, TObject, "C.take", &[3])]);
        assert_eq!(same(&taken), Ok(()));
        let put = Instr::Vdecl(4, Object, Expr::Ctor(ctor(1, 1), vec![Arg::Var(3)]));
        let why = "a loop that goes round in too many states".to_string();
        assert_eq!(same(&of(&[put])), Err(why));
    }

    /// spec 048 FR8: two loops of which one asks at its beginning and the other one at its end are never both at a jump at one moment, so
    /// that no state is met again: they are followed as deep as it goes, which a thread's stack has room for. (No pass turns a loop round.)
    #[test]
    fn a_loop_turned_round_is_followed_only_so_deep() {
        let take = |y, x| call(y, TObject, "C.take", &[x]);
        let is = |b, x| call(b, UInt8, "B.is", &[x]);
        // block 1 (3) := case is 3 of 0 => ret 3 | 1 => jmp 1 (take 3); jmp 1 (1)
        let old = {
            let again = body(&[take(4, 3)], Terminal::Jmp(1, vec![Arg::Var(4)]));
            let asks = case(&[is(5, 3)], 5, UInt8, [ret(&[], 3), again]);
            let block = Instr::Jdecl(1, vec![param(3, false, TObject)], asks);
            body(&[block], Terminal::Jmp(1, vec![Arg::Var(1)]))
        };
        // case is 1 of 0 => ret 1 | 1 => block 2 (7) := let 8 := take 7; case is 8 of 0 => ret 8 | 1 => jmp 2 (8); jmp 2 (1)
        let new = {
            let back = body(&[], Terminal::Jmp(2, vec![Arg::Var(8)]));
            let asks = case(&[take(8, 7), is(9, 8)], 9, UInt8, [ret(&[], 8), back]);
            let block = Instr::Jdecl(2, vec![param(7, false, TObject)], asks);
            let enter = body(&[block], Terminal::Jmp(2, vec![Arg::Var(1)]));
            case(&[is(6, 1)], 6, UInt8, [ret(&[], 1), enter])
        };
        // (as much as a thread of a program's has, for code that isn't optimized)
        let on_a_thread = move || {
            let params = [param(1, false, TObject), param(2, false, UInt8)];
            check(&params, TObject, &old, &new, &[])
        };
        let thread = slean_base::thread::Builder::new().stack_size(8 << 20);
        let said = thread.spawn(on_a_thread).unwrap().join().unwrap();
        assert_eq!(said, Err("too deep".into()));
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
