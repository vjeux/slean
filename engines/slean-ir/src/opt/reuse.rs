//! spec 048 FR5: a new object is written into a cell the function has just emptied, instead of
//! freeing the one and allocating the other. Lean's compiler does this ([`Expr::Reuse`], its
//! `ResetReuse.lean`), but where a join point's body can take the cell it does not look at the code
//! before the jump, and frees it there.
//!
//! [`propose`] proposes; two checks, each proved in Lean, decide. [`moved`]: the new code is the
//! old one with frees moved later, some to a constructor that writes the cell, so it returns what
//! the old code could return and ends when it does (`proofs/ir-ownership/Own/Same.lean`, for a new
//! object that starts with whatever its memory held; [`numbers`] is for the numbers in it).
//! [`super::own::certify`]: a cell written is the function's alone, of that constructor's layout, and
//! nothing reads it after. A function either says no to is compiled as it was.

#![forbid(unsafe_code)]

use crate::code::{FxMap, FxSet};
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, IrType, JoinPointId, Left, Param, Terminal,
    VarId,
};

/// The longest function that is looked at, in instructions: the checks take a pass over the state
/// at each.
const MAX_INSTRS: usize = 20_000;

/// The variables whose cells wait at a join point: freed by the old code before each jump to it, and
/// by the new one, or written, in its body.
pub type Waiting = FxMap<JoinPointId, Vec<VarId>>;

/// Whether `new` does what `old` does, with cells written again instead of freed: [`moved`], and
/// [`numbers`].
pub fn second_check(waiting: &Waiting, old: &FnBody, new: &FnBody) -> bool {
    moved(waiting, &[], old, new) && numbers(new)
}

/// Whether `new` is `old` with frees moved later, some to a constructor of the cell's layout that
/// writes it (`Own.movedB`). `pend`: the variables whose cells the old code has freed and the new one
/// has not, yet; none may be left at a tail call, which would no longer be one.
fn moved(waiting: &Waiting, pend: &[VarId], old: &FnBody, new: &FnBody) -> bool {
    let mut pend = pend.to_vec();
    let at = |j: &JoinPointId| waiting.get(j).map_or(&[][..], |w| w);
    let take = |pend: &mut Vec<VarId>, y: VarId| match pend.iter().position(|&x| x == y) {
        Some(k) => {
            pend.remove(k);
            true
        }
        None => false,
    };
    let (mut i, mut k) = (0, 0);
    loop {
        let (a, b) = (old.instrs.get(i), new.instrs.get(k));
        match (a, b) {
            (Some(Instr::Del(x)), Some(Instr::Del(y))) if x == y => {
                i += 1;
                k += 1;
            }
            (_, Some(Instr::Del(y))) if pend.contains(y) => {
                take(&mut pend, *y);
                k += 1;
            }
            (Some(Instr::Del(x)), _) => {
                if pend.contains(x) {
                    return false;
                }
                pend.insert(0, *x);
                i += 1;
            }
            (Some(Instr::Vdecl(x, t, e)), Some(Instr::Vdecl(y, u, f))) => {
                let same = e == f
                    || matches!((e, f), (Expr::Ctor(c, ys), Expr::Reuse(z, d, _, zs))
                        if c.is_ref() && c == d && ys == zs && take(&mut pend, *z));
                let tail = !pend.is_empty() && tail_call(*x, e, &old.instrs[i + 1..], &old.term);
                if !same || x != y || t != u || pend.contains(x) || tail {
                    return false;
                }
                i += 1;
                k += 1;
            }
            (Some(Instr::Jdecl(j, ps, b)), Some(Instr::Jdecl(l, qs, c))) => {
                let free = ps.iter().all(|p| !at(j).contains(&p.x));
                if j != l || ps != qs || !free || !moved(waiting, at(j), b, c) {
                    return false;
                }
                i += 1;
                k += 1;
            }
            (Some(a), Some(b)) if a == b => {
                i += 1;
                k += 1;
            }
            (None, None) => break,
            _ => return false,
        }
    }
    match (&old.term, &new.term) {
        (Terminal::Ret(a), Terminal::Ret(b)) => a == b && pend.is_empty(),
        (Terminal::Jmp(j, ys), Terminal::Jmp(l, zs)) => {
            // (`pend` has no variable twice.)
            let same = pend.len() == at(j).len() && at(j).iter().all(|x| pend.contains(x));
            j == l && ys == zs && same
        }
        (Terminal::Unreachable, Terminal::Unreachable) => true,
        (
            Terminal::Case { tid, x, x_ty, alts },
            Terminal::Case {
                tid: tid2,
                x: y,
                x_ty: y_ty,
                alts: alts2,
            },
        ) => {
            tid == tid2
                && x == y
                && x_ty == y_ty
                && alts.len() == alts2.len()
                && alts.iter().zip(alts2).all(|(a, b)| match (a, b) {
                    (Alt::Ctor(c, a), Alt::Ctor(d, b)) => c == d && moved(waiting, &pend, a, b),
                    (Alt::Default(a), Alt::Default(b)) => moved(waiting, &pend, a, b),
                    _ => false,
                })
        }
        _ => false,
    }
}

type Joins<'a> = FxMap<JoinPointId, (&'a [Param], &'a FnBody)>;

/// Whether each cell written again in `b` gets all its numbers before anything else is done: it still
/// holds those of its last object. (In the proof a new object starts with any numbers, so that the old
/// code could have found these too; slean's allocator clears the last word, so it could not here.)
fn numbers(b: &FnBody) -> bool {
    let mut joins = Joins::default();
    find_joins(b, &mut joins);
    let mut bodies: Vec<&FnBody> = joins.values().map(|&(_, b)| b).collect();
    bodies.push(b);
    bodies.into_iter().all(|b| numbers_in(b, &joins))
}

fn find_joins<'a>(b: &'a FnBody, joins: &mut Joins<'a>) {
    for i in &b.instrs {
        if let Instr::Jdecl(j, ps, jb) = i {
            joins.entry(*j).or_insert((ps, jb));
            find_joins(jb, joins);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| find_joins(body_of(a), joins));
    }
}

/// [`numbers`], for `b` and its alternatives, without its join points.
fn numbers_in(b: &FnBody, joins: &Joins) -> bool {
    b.instrs.iter().enumerate().all(|(k, i)| match i {
        Instr::Vdecl(x, _, Expr::Reuse(_, c, _, _)) => numbers_written(*x, c, b, k + 1, joins),
        _ => true,
    }) && match &b.term {
        Terminal::Case { alts, .. } => alts.iter().all(|a| numbers_in(body_of(a), joins)),
        _ => true,
    }
}

/// Whether the code of `b` from `k`, and of the join point it goes on at, writes each number of `x`,
/// made by `c`, before anything else.
fn numbers_written(mut x: VarId, c: &CtorInfo, b: &FnBody, k: usize, joins: &Joins) -> bool {
    let words = 8 * c.usize as usize;
    let mut left = vec![true; words + c.ssize as usize];
    let (mut b, mut k) = (b, k);
    // (Lean writes a cell's numbers behind one jump at most; a loop of jumps ends here.)
    for _ in 0..4 {
        for i in &b.instrs[k..] {
            let at = match i {
                Instr::USet(y, k, _) if *y == x && *k >= c.size => {
                    let at = 8 * (k - c.size) as usize;
                    at..at + 8
                }
                Instr::SSet(y, n, off, _, ty) if *y == x && *n == c.size + c.usize => {
                    let bytes = match ty {
                        IrType::UInt8 => 1,
                        IrType::UInt16 => 2,
                        IrType::UInt32 | IrType::Float32 => 4,
                        IrType::UInt64 | IrType::Float => 8,
                        _ => return false,
                    };
                    let at = words + *off as usize;
                    at..at + bytes
                }
                Instr::Vdecl(_, _, Expr::Lit(..)) => continue,
                _ => return !left.contains(&true),
            };
            match left.get_mut(at) {
                Some(bytes) => bytes.fill(false),
                None => return false,
            }
        }
        let Terminal::Jmp(j, ys) = &b.term else { break };
        let (Some((ps, jb)), Some(at)) = (joins.get(j), ys.iter().position(|y| *y == Arg::Var(x)))
        else {
            break;
        };
        let Some(p) = ps.get(at) else { break };
        (x, b, k) = (p.x, jb, 0);
    }
    !left.contains(&true)
}

/// Whether `let x := e` is a call whose result is returned at once, `rest` and `term` following it.
fn tail_call(x: VarId, e: &Expr, rest: &[Instr], term: &Terminal) -> bool {
    let call = match e {
        Expr::Fap(_, ys) => !ys.is_empty(),
        Expr::Ap(..) => true,
        _ => false,
    };
    call && rest.is_empty() && *term == Terminal::Ret(Arg::Var(x))
}

fn same_layout(c: &CtorInfo, d: &CtorInfo) -> bool {
    c.size == d.size && c.usize == d.usize && c.ssize == d.ssize
}

/// The constructor a variable's cell was made by, as far as the code says; `None`: more than one.
type Made = FxMap<VarId, Option<CtorInfo>>;

/// What each join point's parameters are given, from every jump to it.
struct Given<'a> {
    params: FxMap<JoinPointId, &'a [Param]>,
    made: Made,
    changed: bool,
}

impl<'a> Given<'a> {
    fn body(&mut self, b: &'a FnBody, made: &mut Made) {
        for i in &b.instrs {
            match i {
                Instr::Jdecl(j, ps, jb) => {
                    self.params.insert(*j, ps);
                    let mut inner = made.clone();
                    self.body(jb, &mut inner);
                }
                i => note(i, made),
            }
        }
        match &b.term {
            Terminal::Case { x, alts, .. } => {
                for a in alts {
                    let mut inner = made.clone();
                    self.body(arm(*x, a, &mut inner), &mut inner);
                }
            }
            Terminal::Jmp(j, ys) => {
                let ps = self.params.get(j).copied().unwrap_or_default();
                for (p, y) in ps.iter().zip(ys) {
                    let Arg::Var(y) = y else { continue };
                    // (A tagged scalar frees nothing and takes nothing.)
                    let new = match made.get(y).or_else(|| self.made.get(y)) {
                        Some(Some(c)) if !c.is_ref() => continue,
                        Some(c) => c.clone(),
                        None => None,
                    };
                    let known = self.made.get(&p.x);
                    let both = match (known, &new) {
                        (None, _) => new.clone(),
                        (Some(Some(a)), Some(b)) if same_layout(a, b) => Some(a.clone()),
                        _ => None,
                    };
                    if known != Some(&both) {
                        self.made.insert(p.x, both);
                        self.changed = true;
                    }
                }
            }
            _ => {}
        }
    }
}

/// What `i` says of what it binds.
fn note(i: &Instr, made: &mut Made) {
    if let Instr::Vdecl(x, _, Expr::Ctor(c, _) | Expr::Reuse(_, c, _, _)) = i {
        made.insert(*x, Some(c.clone()));
    }
}

/// The body of an alternative of `x`, what it says of `x` noted.
fn arm<'a>(x: VarId, a: &'a Alt, made: &mut Made) -> &'a FnBody {
    match a {
        Alt::Ctor(c, b) => {
            made.insert(x, Some(c.clone()));
            b
        }
        Alt::Default(b) => b,
    }
}

/// Where the cell of one variable goes in the code after its `del`.
struct Cell<'a> {
    x: VarId,
    made: &'a CtorInfo,
    /// The join points of that code it waits at.
    takers: FxSet<JoinPointId>,
}

/// The instructions and jumps of `b` and its alternatives, without those of its join points.
fn each<'b>(b: &'b FnBody, f: &mut dyn FnMut(Result<&'b Instr, JoinPointId>)) {
    b.instrs.iter().for_each(|i| f(Ok(i)));
    match &b.term {
        Terminal::Case { alts, .. } => alts.iter().for_each(|a| each(body_of(a), f)),
        Terminal::Jmp(j, _) => f(Err(*j)),
        _ => {}
    }
}

fn join_points<'b>(b: &'b FnBody, out: &mut Vec<(JoinPointId, &'b FnBody)>) {
    let mut found = Vec::new();
    each(b, &mut |i| {
        if let Ok(Instr::Jdecl(j, _, jb)) = i {
            found.push((*j, jb));
        }
    });
    for (j, jb) in found {
        out.push((j, jb));
        join_points(jb, out);
    }
}

/// The numbers of `b`'s join points.
pub fn join_numbers(b: &FnBody) -> Vec<JoinPointId> {
    let mut joins = Vec::new();
    join_points(b, &mut joins);
    joins.into_iter().map(|j| j.0).collect()
}

impl<'a> Cell<'a> {
    /// The cell of `x`, for the code `after` its `del`; none if nothing there can take it.
    fn new(x: VarId, made: &'a CtorInfo, after: &FnBody) -> Option<Self> {
        let mut c = Cell {
            x,
            made,
            takers: FxSet::default(),
        };
        let mut joins = Vec::new();
        join_points(after, &mut joins);
        loop {
            let n = c.takers.len();
            for (j, b) in &joins {
                if !c.takers.contains(j) && c.taken_in(b) {
                    c.takers.insert(*j);
                }
            }
            if c.takers.len() == n {
                break;
            }
        }
        c.taken_in(after).then_some(c)
    }

    fn fits(&self, i: &Instr) -> bool {
        matches!(i, Instr::Vdecl(_, _, Expr::Ctor(d, _)) if d.is_ref() && same_layout(self.made, d))
    }

    fn waits_in(&self, b: &FnBody) -> bool {
        let mut w = false;
        each(b, &mut |i| {
            w |= matches!(i, Err(j) if self.takers.contains(&j))
        });
        w
    }

    fn taken_in(&self, b: &FnBody) -> bool {
        let mut w = false;
        each(b, &mut |i| w |= i.is_ok_and(|i| self.fits(i)));
        w || self.waits_in(b)
    }

    /// `b`, entered with the cell: written by a constructor on each path that has one and does not
    /// come to a join point the cell waits at; freed at the start of an alternative that has neither.
    /// `cells`: the variables of the objects written into one.
    fn give(&self, b: &FnBody, cells: &mut FxSet<VarId>) -> FnBody {
        let mut b = b.clone();
        if !self.taken_in(&b) {
            b.instrs.insert(0, Instr::Del(self.x));
            return b;
        }
        let waits = self.waits_in(&b);
        for i in &mut b.instrs {
            if !waits && self.fits(i) {
                let Instr::Vdecl(y, _, e) = i else { continue };
                let Expr::Ctor(d, ys) = &*e else { continue };
                *e = Expr::Reuse(self.x, d.clone(), Left::default(), ys.clone());
                cells.insert(*y);
                return b;
            }
            if let Instr::Jdecl(j, _, jb) = i
                && self.takers.contains(j)
            {
                *jb = self.give(jb, cells);
            }
        }
        if let Terminal::Case { alts, .. } = &mut b.term {
            for a in alts {
                let (Alt::Ctor(_, ab) | Alt::Default(ab)) = a;
                *ab = self.give(ab, cells);
            }
        }
        b
    }
}

fn body_of(a: &Alt) -> &FnBody {
    match a {
        Alt::Ctor(_, b) | Alt::Default(b) => b,
    }
}

/// `b` with each cell freed in it written instead where [`Cell::new`] finds a constructor for it.
fn rewrite(
    b: &FnBody,
    given: &Made,
    made: &mut Made,
    waiting: &mut Waiting,
    cells: &mut FxSet<VarId>,
) -> FnBody {
    let mut out = Vec::with_capacity(b.instrs.len());
    let mut rest = std::borrow::Cow::Borrowed(b);
    let mut k = 0;
    while k < rest.instrs.len() {
        let i = &rest.instrs[k];
        k += 1;
        match i {
            Instr::Del(x) => {
                if let Some(Some(c)) = made.get(x).or_else(|| given.get(x)) {
                    let after = FnBody {
                        instrs: rest.instrs[k..].to_vec(),
                        term: rest.term.clone(),
                    };
                    if let Some(cell) = Cell::new(*x, c, &after) {
                        for j in &cell.takers {
                            waiting.entry(*j).or_default().push(*x);
                        }
                        rest = std::borrow::Cow::Owned(cell.give(&after, cells));
                        k = 0;
                        continue;
                    }
                }
                out.push(i.clone());
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut inner = made.clone();
                let jb = rewrite(jb, given, &mut inner, waiting, cells);
                out.push(Instr::Jdecl(*j, ps.clone(), jb));
            }
            i => {
                note(i, made);
                out.push(i.clone());
            }
        }
    }
    let term = match &rest.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| {
                    let mut inner = made.clone();
                    let b = rewrite(arm(*x, a, &mut inner), given, &mut inner, waiting, cells);
                    match a {
                        Alt::Ctor(c, _) => Alt::Ctor(c.clone(), b),
                        Alt::Default(_) => Alt::Default(b),
                    }
                })
                .collect(),
        },
        t => t.clone(),
    };
    FnBody { instrs: out, term }
}

fn size(b: &FnBody) -> usize {
    let inner: usize = b
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Jdecl(_, _, b) => size(b),
            _ => 0,
        })
        .sum();
    let arms: usize = match &b.term {
        Terminal::Case { alts, .. } => alts.iter().map(|a| size(body_of(a))).sum(),
        _ => 0,
    };
    b.instrs.len() + inner + arms
}

fn frees(b: &FnBody) -> bool {
    b.instrs.iter().any(|i| match i {
        Instr::Del(_) => true,
        Instr::Jdecl(_, _, b) => frees(b),
        _ => false,
    }) || matches!(&b.term, Terminal::Case { alts, .. } if alts.iter().any(|a| frees(body_of(a))))
}

/// A function some of whose new objects are written into cells it had emptied, as [`propose`] made it;
/// [`super::judged::Judged::reused`] decides.
pub struct Reused {
    decl: Decl,
    waiting: Waiting,
    cells: FxSet<VarId>,
}

impl Reused {
    pub fn decl(&self) -> &Decl {
        &self.decl
    }

    /// The cells that wait at its join points, for the second check.
    pub fn waiting(&self) -> &Waiting {
        &self.waiting
    }

    /// The variables of the objects written into a cell.
    pub fn cells(&self) -> &FxSet<VarId> {
        &self.cells
    }
}

/// `d` with new objects written into the cells it frees, if it frees one it could write.
pub fn propose(d: &Decl) -> Option<Reused> {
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
    if !frees(body) || size(body) > MAX_INSTRS {
        return None;
    }
    let mut given = Given {
        params: FxMap::default(),
        made: Made::default(),
        changed: true,
    };
    while std::mem::take(&mut given.changed) {
        given.body(body, &mut Made::default());
    }
    let mut cells = FxSet::default();
    let mut waiting = Waiting::default();
    let new = rewrite(
        body,
        &given.made,
        &mut Made::default(),
        &mut waiting,
        &mut cells,
    );
    if cells.is_empty() {
        return None;
    }
    Some(Reused {
        decl: Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body: new,
            info: info.clone(),
        },
        waiting,
        cells,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::name::Name;
    use crate::opt::own;
    use crate::types::{DeclInfo, LitObj, LitVal, Nat};
    use IrType::{TObject, UInt8};
    use std::rc::Rc;

    fn info(cidx: u32, size: u32, usize: u32, ssize: u32) -> CtorInfo {
        CtorInfo {
            name: Name::from_dotted("T.k"),
            cidx,
            size,
            usize,
            ssize,
        }
    }

    /// The constructor most tests use: two objects.
    fn pair() -> CtorInfo {
        info(1, 2, 0, 0)
    }

    fn vars(xs: &[VarId]) -> Vec<Arg> {
        xs.iter().map(|&x| Arg::Var(x)).collect()
    }

    fn set(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, TObject, e)
    }

    fn new(x: VarId, c: CtorInfo) -> Instr {
        set(x, Expr::Ctor(c, vars(&[8, 9])))
    }

    fn write(x: VarId, cell: VarId, c: CtorInfo) -> Instr {
        set(x, Expr::Reuse(cell, c, Left::default(), vars(&[8, 9])))
    }

    fn dec(x: VarId) -> Instr {
        Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: true,
        }
    }

    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        set(x, Expr::Fap(Name::from_dotted(f), vars(ys)))
    }

    fn body(instrs: Vec<Instr>, term: Terminal) -> FnBody {
        FnBody { instrs, term }
    }

    fn ret(instrs: Vec<Instr>, x: VarId) -> FnBody {
        body(instrs, Terminal::Ret(Arg::Var(x)))
    }

    fn case(instrs: Vec<Instr>, x: VarId, alts: Vec<FnBody>) -> FnBody {
        let alts = alts.into_iter().enumerate();
        let term = Terminal::Case {
            tid: Name::from_dotted("Bool").into(),
            x,
            x_ty: UInt8,
            // fits: a few alternatives
            alts: alts
                .map(|(k, b)| Alt::Ctor(info(k as u32, 0, 0, 0), b))
                .collect(),
        };
        body(instrs, term)
    }

    fn param(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: TObject,
        }
    }

    fn waiting(at: &[(JoinPointId, &[VarId])]) -> Waiting {
        at.iter().map(|(j, xs)| (*j, xs.to_vec())).collect()
    }

    /// What a function that `T.f` calls takes and gives.
    fn sig(f: &Name) -> Option<Rc<own::Sig>> {
        (*f != Name::from_dotted("T.f")).then(|| {
            Rc::new(own::Sig {
                params: vec![param(1)],
                untouched: Vec::new(),
                c: false,
                ret: IrType::Object,
                held: Vec::new(),
                held_ret: false,
                element: None,
                on_array: None,
                c_fn: None,
                counted: false,
            })
        })
    }

    /// What the pass makes of `T.f (x_1 x_2 : object)`, whose callees take what they are given, or why the
    /// checks refuse that.
    fn pass(b: FnBody) -> Option<Result<Reused, String>> {
        let d = Decl::Fdecl {
            name: Name::from_dotted("T.f"),
            params: vec![param(1), param(2)],
            ty: TObject,
            body: b,
            info: DeclInfo {
                sorry_dep: None,
                max_jp: 9,
                max_var: 99,
            },
        };
        let new = propose(&d)?;
        let (Decl::Fdecl { body: was, .. }, Decl::Fdecl { body: is, .. }) = (&d, new.decl()) else {
            unreachable!()
        };
        assert!(second_check(new.waiting(), was, is));
        let checked = own::certify(new.decl(), &Default::default(), &sig);
        Some(checked.map(|_| new))
    }

    /// `x_1`, one cell of the constructor [`pair`] that is the function's alone, emptied into `x_8` and
    /// `x_9`; then `b`. A shared one is copied.
    fn emptied(b: FnBody) -> FnBody {
        let mut alone = vec![set(8, Expr::Proj(0, 1)), set(9, Expr::Proj(1, 1))];
        alone.extend(b.instrs);
        let shared = ret(vec![], 1);
        let test = Instr::Vdecl(3, UInt8, Expr::IsShared(1));
        let is_pair = case(vec![test], 3, vec![body(alone, b.term), shared]);
        body(
            vec![],
            Terminal::Case {
                tid: Name::from_dotted("T").into(),
                x: 1,
                x_ty: TObject,
                alts: vec![
                    Alt::Ctor(info(0, 0, 0, 0), ret(vec![], 1)),
                    Alt::Ctor(pair(), is_pair),
                ],
            },
        )
    }

    /// `d`, `x_5` leaving `left` in the cell that it's written into; and what the check says of that.
    fn claimed(d: &Decl, left: &Left) -> Result<(), String> {
        fn claim(b: &mut FnBody, left: &Left) {
            for i in &mut b.instrs {
                match i {
                    Instr::Vdecl(5, _, Expr::Reuse(_, _, l, _)) => l.clone_from(left),
                    Instr::Jdecl(_, _, b) => claim(b, left),
                    _ => {}
                }
            }
            if let Terminal::Case { alts, .. } = &mut b.term {
                for Alt::Ctor(_, b) | Alt::Default(b) in alts {
                    claim(b, left);
                }
            }
        }
        let mut d = d.clone();
        if let Decl::Fdecl { body, .. } = &mut d {
            claim(body, left);
        }
        own::certify(&d, &Default::default(), &sig).map(drop)
    }

    /// What each object written into a cell leaves there as it is, that the check knows to be the same.
    fn left_in(b: &FnBody, out: &mut Vec<Left>) {
        for i in &b.instrs {
            match i {
                Instr::Vdecl(_, _, Expr::Reuse(_, _, left, _)) => out.push(left.clone()),
                Instr::Jdecl(_, _, b) => left_in(b, out),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for Alt::Ctor(_, b) | Alt::Default(b) in alts {
                left_in(b, out);
            }
        }
    }

    /// spec 048 FR5: what the new object has in common with what is in the cell is left there, its tag and each field that is
    /// known to be the same, and nothing asks whether the cell is there; whoever claims more than that is refused. Where the cell
    /// comes on one of two ways only, it is asked for, and what is the same where it's there is left all the same.
    #[test]
    fn what_is_there_already_is_left_in_the_cell() {
        let left = |cell, tag, fields: &[u32]| Left {
            cell,
            tag,
            fields: fields.to_vec(),
        };
        let of = |c: CtorInfo, ys: &[VarId]| set(5, Expr::Ctor(c, vars(ys)));
        let other = info(2, 2, 0, 0);
        for (made, want) in [
            (vec![of(pair(), &[8, 9])], left(true, true, &[0, 1])),
            (vec![of(other, &[8, 9])], left(true, false, &[0, 1])),
            (vec![of(pair(), &[9, 8])], left(true, true, &[])),
            (
                vec![call(6, "T.g", &[8]), of(pair(), &[6, 9])],
                left(true, true, &[1]),
            ),
        ] {
            let freed = [vec![Instr::Del(1)], made].concat();
            let new = pass(emptied(ret(freed, 5))).unwrap().unwrap();
            let d = own::leaving(new.decl(), new.cells(), &sig).unwrap();
            let Decl::Fdecl { body, .. } = &d else {
                unreachable!()
            };
            let mut found = Vec::new();
            left_in(body, &mut found);
            assert_eq!(found, [want.clone()]);
            assert_eq!(claimed(&d, &want), Ok(()));
            // less, and more
            assert_eq!(claimed(&d, &Left::default()), Ok(()));
            if !want.tag {
                let said = claimed(&d, &left(true, true, &want.fields)).unwrap_err();
                assert!(said.contains("the tag of x_1 is left as it is"), "{said}");
            }
            for i in (0..3).filter(|i| !want.fields.contains(i)) {
                let said = claimed(&d, &left(true, want.tag, &[i])).unwrap_err();
                assert!(said.contains("a field of x_1 is left as it is"), "{said}");
            }
        }
        // `x_7`: the cell on one way, none on the other
        let jump = |y| body(vec![], Terminal::Jmp(4, vec![y]));
        let write = |ys: &[VarId]| set(5, Expr::Reuse(7, pair(), Left::default(), vars(ys)));
        for (ys, fields) in [([8, 9], &[0, 1][..]), ([9, 8], &[])] {
            let joined = Instr::Jdecl(4, vec![param(7)], ret(vec![write(&ys)], 5));
            let ways = vec![
                jump(Arg::Var(1)),
                body(vec![Instr::Del(1)], jump(Arg::Erased).term),
            ];
            let asked = Instr::Vdecl(6, UInt8, Expr::Unbox(2));
            let d = Decl::Fdecl {
                name: Name::from_dotted("T.f"),
                params: vec![param(1), param(2)],
                ty: TObject,
                body: emptied(case(vec![joined, asked], 6, ways)),
                info: DeclInfo::default(),
            };
            let d = own::leaving(&d, &[5].into_iter().collect(), &sig).unwrap();
            let Decl::Fdecl { body, .. } = &d else {
                unreachable!()
            };
            let mut found = Vec::new();
            left_in(body, &mut found);
            assert_eq!(found, [left(false, true, fields)]);
            let said = claimed(&d, &left(true, true, fields)).unwrap_err();
            let none = "nothing asks whether x_7 is a cell, and it is none";
            assert!(said.contains(none), "{said}");
        }
        // the cell on both ways, one of which wrote another value into its first field: only what holds on both is left
        for (first, fields) in [(8, &[0, 1][..]), (9, &[1])] {
            let joined = Instr::Jdecl(4, vec![param(7)], ret(vec![write(&[8, 9])], 5));
            let wrote = Instr::Set(1, 0, Arg::Var(first));
            let ways = vec![jump(Arg::Var(1)), body(vec![wrote], jump(Arg::Var(1)).term)];
            let asked = Instr::Vdecl(6, UInt8, Expr::Unbox(2));
            let d = Decl::Fdecl {
                name: Name::from_dotted("T.f"),
                params: vec![param(1), param(2)],
                ty: TObject,
                body: emptied(case(vec![joined, asked], 6, ways)),
                info: DeclInfo::default(),
            };
            let d = own::leaving(&d, &[5].into_iter().collect(), &sig).unwrap();
            let Decl::Fdecl { body, .. } = &d else {
                unreachable!()
            };
            let mut found = Vec::new();
            left_in(body, &mut found);
            assert_eq!(found, [left(true, true, fields)], "x_{first}");
        }
    }

    /// spec 048 FR5: a free may move past each kind of instruction it stood before, and nowhere else: not
    /// past the end, and not into one of two alternatives only. (Of the copies damaged on purpose
    /// that both checks accept, these are the kinds.)
    #[test]
    fn a_free_may_move_past_what_does_not_touch_its_cell() {
        let past = [
            new(5, pair()),
            call(5, "T.g", &[2]),
            dec(2),
            Instr::Del(2),
            Instr::Set(2, 0, Arg::Var(8)),
            Instr::Jdecl(4, vec![param(6)], ret(vec![], 6)),
        ];
        for i in past {
            let was = ret(vec![Instr::Del(1), i.clone()], 8);
            let is = ret(vec![i.clone(), Instr::Del(1)], 8);
            let none = ret(vec![i.clone()], 8);
            assert!(second_check(&waiting(&[]), &was, &is), "{i:?}");
            assert!(!second_check(&waiting(&[]), &was, &none), "{i:?}");
            // the other way it is `i` that moves, which only a free may
            let free = matches!(i, Instr::Del(_));
            assert_eq!(second_check(&waiting(&[]), &is, &was), free, "{i:?}");
        }
        let was = case(vec![Instr::Del(1)], 3, vec![ret(vec![], 8), ret(vec![], 9)]);
        let both = |x: FnBody, y| case(vec![], 3, vec![x, y]);
        let freed = || ret(vec![Instr::Del(1)], 8);
        let is = both(freed(), ret(vec![Instr::Del(1)], 9));
        assert!(second_check(&waiting(&[]), &was, &is));
        let one = both(freed(), ret(vec![], 9));
        assert!(!second_check(&waiting(&[]), &was, &one));
    }

    /// spec 048 FR5: no cell waits at a call whose result is returned at once, which would no longer be a
    /// tail call: a loop would use up the stack.
    #[test]
    fn a_free_does_not_end_a_tail_call() {
        let f = |after: bool| {
            let mut is = vec![call(5, "T.f", &[8, 9]), Instr::Del(1)];
            if !after {
                is.swap(0, 1);
            }
            ret(is, 5)
        };
        assert!(!second_check(&waiting(&[]), &f(false), &f(true)));
        let other = ret(vec![Instr::Del(1), call(5, "T.f", &[8, 9])], 8);
        let moved = ret(vec![call(5, "T.f", &[8, 9]), Instr::Del(1)], 8);
        assert!(second_check(&waiting(&[]), &other, &moved));
    }

    /// spec 048 FR5: a cell waits at a join point only when every jump there comes with it, and only as
    /// the certificate says; a jump back comes with none.
    #[test]
    fn every_jump_comes_with_the_cells_that_wait() {
        let jump = |is: Vec<Instr>| body(is, Terminal::Jmp(4, vars(&[8])));
        let f = |makes: Instr, first: Vec<Instr>, second: Vec<Instr>| {
            let join = Instr::Jdecl(4, vec![param(6)], ret(vec![makes], 5));
            case(vec![join], 3, vec![jump(first), jump(second)])
        };
        let del = || vec![Instr::Del(1)];
        let was = f(new(5, pair()), del(), del());
        let is = f(write(5, 1, pair()), vec![], vec![]);
        assert!(second_check(&waiting(&[(4, &[1])]), &was, &is));
        assert!(
            !second_check(&waiting(&[]), &was, &is),
            "nothing said to wait"
        );
        assert!(!second_check(&waiting(&[(4, &[1, 2])]), &was, &is));
        // one of the two jumps had not freed it
        let was = f(new(5, pair()), del(), vec![]);
        assert!(!second_check(&waiting(&[(4, &[1])]), &was, &is));
        // from its own body, back into it
        let back = |i: Instr, is: Vec<Instr>| {
            let again = case(vec![i], 3, vec![ret(vec![], 5), jump(is)]);
            let join = Instr::Jdecl(4, vec![param(6)], again);
            body(vec![join, Instr::Del(1)], Terminal::Jmp(4, vars(&[8])))
        };
        let was = back(new(5, pair()), vec![]);
        let mut is = back(write(5, 1, pair()), vec![]);
        is.instrs.pop();
        assert!(!second_check(&waiting(&[(4, &[1])]), &was, &is));
    }

    /// spec 048 FR5: a cell written again gets each of its numbers before anything else is done, behind a
    /// jump too: it holds those of its last object, where a new cell's last word is 0.
    #[test]
    fn a_reused_cell_keeps_no_number() {
        let c = || info(1, 2, 1, 2);
        let number = |x: VarId, off: u32| Instr::SSet(x, 3, off, 7, UInt8);
        let all = || vec![Instr::USet(5, 2, 7), number(5, 1), number(5, 0)];
        let check = |after: Vec<Instr>, term: Terminal| {
            let mut was = vec![Instr::Del(1), new(5, c())];
            let mut is = vec![write(5, 1, c())];
            was.extend(after.clone());
            is.extend(after);
            let (was, is) = (body(was, term.clone()), body(is, term));
            let join = |b: FnBody| {
                let head = vec![Instr::USet(6, 2, 7), number(6, 0), number(6, 1)];
                let mut b = b;
                b.instrs
                    .insert(0, Instr::Jdecl(4, vec![param(6)], ret(head, 6)));
                b
            };
            second_check(&waiting(&[]), &join(was), &join(is))
        };
        let end = || Terminal::Ret(Arg::Var(5));
        assert!(check(all(), end()));
        for k in 0..3 {
            let mut some = all();
            some.remove(k);
            assert!(!check(some, end()), "number {k} not written");
        }
        // its last word is read before it is written
        let read = Instr::Vdecl(10, UInt8, Expr::SProj(3, 1, 5));
        let mut late = all();
        late.insert(1, read);
        assert!(!check(late, end()));
        // (making a literal is nothing done with it)
        let lit = Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj::default());
        let mut with_literal = all();
        with_literal.insert(1, Instr::Vdecl(10, UInt8, lit));
        assert!(check(with_literal, end()));
        // written where the join point it is passed to begins
        assert!(check(vec![], Terminal::Jmp(4, vars(&[5]))));
        assert!(!check(vec![], Terminal::Jmp(4, vars(&[8]))));
    }

    /// The instructions of `b` that write into a cell: how many, and how many free one.
    fn writes_and_frees(b: &FnBody) -> (usize, usize) {
        let mut n = (0, 0);
        let mut count = |b: &FnBody| {
            each(b, &mut |i| match i {
                Ok(Instr::Vdecl(_, _, Expr::Reuse(..))) => n.0 += 1,
                Ok(Instr::Del(_)) => n.1 += 1,
                _ => {}
            })
        };
        count(b);
        let mut joins = Vec::new();
        join_points(b, &mut joins);
        joins.iter().for_each(|(_, b)| count(b));
        n
    }

    fn written(b: FnBody) -> (usize, usize) {
        match pass(b) {
            Some(Ok(new)) => {
                let Decl::Fdecl { body, .. } = new.decl() else {
                    unreachable!("a function")
                };
                let n = writes_and_frees(body);
                assert_eq!(n.0, new.cells().len());
                n
            }
            None => (0, 1),
            Some(Err(why)) => panic!("{why}"),
        }
    }

    /// spec 048 FR5: a cell the function emptied takes the next object of its layout, on each path that
    /// makes one, through a join point too, and is freed on the others. One of another layout is
    /// not written into, though it has the same size.
    #[test]
    fn an_emptied_cell_takes_the_next_object() {
        let f = |c: CtorInfo| emptied(ret(vec![Instr::Del(1), new(5, c)], 5));
        assert_eq!(written(f(pair())), (1, 0));
        assert_eq!(written(f(info(3, 2, 0, 0))), (1, 0), "another constructor");
        // two objects and a `USize`, and three objects
        assert_eq!(written(f(info(1, 2, 1, 0))), (0, 1));
        // one alternative makes an object, one calls on, which may not wait for the free
        let b = case(
            vec![Instr::Del(1), Instr::Vdecl(10, UInt8, Expr::Unbox(2))],
            10,
            vec![
                ret(vec![new(5, pair())], 5),
                ret(vec![dec(8), call(6, "T.g", &[9])], 6),
            ],
        );
        assert_eq!(written(emptied(b)), (1, 1));
        // the object is made behind a jump
        let join = Instr::Jdecl(4, vec![param(6)], ret(vec![new(5, pair()), dec(6)], 5));
        let b = body(vec![Instr::Del(1), join], Terminal::Jmp(4, vars(&[2])));
        assert_eq!(written(emptied(b)), (1, 0));
    }

    /// spec 048 FR4: a function with two join points of one number is refused: the proof takes the first,
    /// code generation the one in scope.
    #[test]
    fn two_join_points_with_one_number_are_refused() {
        let join = || Instr::Jdecl(4, vec![param(6)], ret(vec![], 6));
        let b = body(
            vec![Instr::Del(1), new(5, pair()), join(), join()],
            Terminal::Jmp(4, vars(&[5])),
        );
        let Some(Err(why)) = pass(emptied(b)) else {
            panic!("not refused");
        };
        assert_eq!(why, "two blocks have one number");
    }
}
