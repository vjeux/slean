//! What a function takes out of an array to change it, and puts back into the same slot (spec 015 FR126).
//!
//! `g.set! i (g[i]!.push v)`: while the row is changed, two hold it, the function and `g`. So whoever changes it makes a copy, and only then `set!` writes over the slot and lets
//! go of the old row, which nobody sees again. Here the function asks whether anybody else holds `g`. If not, and `i` lies in it, the slot gets a 0 before the row is changed:
//!
//! ```text
//! let x := Array.get! ◾ d g i;        let x := Array.get! ◾ d g i;
//! inc x;                              inc x;
//! let y := Array.push ◾ x v;          block_1 (e) :=
//! let h := Array.set! ◾ g i y;          let y := Array.push ◾ x v;
//! …                                     let h := Array.set! ◾ e i y;
//!                                       …;
//!                                     let f := isShared g;
//!                                     case f of
//!                                     Bool.false →
//!                                       let n := Array.size ◾ g;
//!                                       let c := Nat.decLt i n;
//!                                       case c of
//!                                       Bool.false → jmp block_1 g
//!                                       Bool.true →
//!                                         let z := 0;
//!                                         let e' := Array.set! ◾ g i z;
//!                                         jmp block_1 e'
//!                                     Bool.true → jmp block_1 g
//! ```
//!
//! Where that's worth it is found here; whether the new code does what the old one does, [`own::taken`](super::own::taken) says. It doesn't go by what's in the slot, only by this:
//! that nobody reads it from there on before it's written.

#![forbid(unsafe_code)]

use super::own::{self, Sigs, Slot};
use super::take::{At, Known, Names, asks, at, entries, is_obj};
use crate::c_fn::{ArrayOp, CFn, Counts, NatOp};
use crate::code::{FxMap, FxSet};
use crate::name::Name;
use crate::rename::{Numbers, Rename};
use crate::types::{
    Alt, Arg, Decl, Expr, FnBody, Instr, IrType, JoinPointId, LitObj, LitVal, Nat, Param, Terminal,
    VarId,
};
use slean_base::name;

/// What's in the array `g` at the index that `k` holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Element {
    g: VarId,
    k: VarId,
}

/// A write of a value into a slot: a call of `f` with `ys`.
#[derive(Clone, Copy)]
struct Write<'a> {
    f: &'a Name,
    ys: &'a [Arg],
    to: Element,
    value: Arg,
}

/// Whether anything in this piece names `x`, the bodies in it included.
pub(super) fn names((instrs, term): At, x: VarId) -> bool {
    let mut found = false;
    let mut is = |y: VarId| found |= y == x;
    instrs.iter().for_each(|i| i.uses(&mut is));
    term.uses(&mut is);
    found || inner((instrs, term)).any(|b| names(at(b), x))
}

/// How many times each variable is named.
pub(super) type Named = FxMap<VarId, u32>;

pub(super) fn note(named: &mut Named, x: VarId) {
    *named.entry(x).or_default() += 1;
}

/// The same of all that `b` names.
pub(super) fn note_all(b: &FnBody, named: &mut Named) {
    b.instrs
        .iter()
        .for_each(|i| i.uses(&mut |x| note(named, x)));
    b.term.uses(&mut |x| note(named, x));
    b.inner().for_each(|b| note_all(b, named));
}

/// The bodies in this piece: its join points', then its alternatives'.
fn inner<'a>((instrs, term): At<'a>) -> impl Iterator<Item = &'a FnBody> {
    let joined = instrs.iter().filter_map(|i| match i {
        Instr::Jdecl(_, _, b) => Some(b),
        _ => None,
    });
    let alts = match term {
        Terminal::Case { alts, .. } => &alts[..],
        _ => &[],
    };
    joined.chain(alts.iter().map(Alt::body))
}

/// The slots that `b` may read, and those that it may write, by its calls' arguments alone: whoever calls no function that does both has none to empty.
fn slots(b: &FnBody) -> [FxSet<Element>; 2] {
    let (mut reads, mut writes) = (FxSet::default(), FxSet::default());
    let mut todo = vec![b];
    while let Some(b) = todo.pop() {
        for i in &b.instrs {
            let Instr::Vdecl(_, _, Expr::Fap(_, ys)) = i else {
                continue;
            };
            let two = |k: usize| match ys.get(k..k + 2) {
                Some(&[Arg::Var(g), Arg::Var(k)]) => Some(Element { g, k }),
                _ => None,
            };
            match &ys[..] {
                [Arg::Erased, _, _, _, rest @ ..] if rest.iter().all(|y| *y == Arg::Erased) => {
                    reads.extend([two(1), two(2)].into_iter().flatten());
                    writes.extend(two(1));
                }
                _ => {}
            }
        }
        todo.extend(b.inner());
    }
    [reads, writes]
}

struct Emptying<'a> {
    sigs: &'a Sigs<'a>,
    /// Whether slots may be emptied before the instruction of that number.
    may: &'a dyn Fn(u32) -> bool,
    code: &'a Names<'a>,
    /// What's known where each join point is entered.
    entries: FxMap<JoinPointId, Known>,
    /// Of each variable that may hold an array's element, as it was read or as a join point is given it: which one.
    elements: FxMap<VarId, Element>,
    /// How often each variable is named in the whole function, and in what was gone over by now.
    named: Named,
    passed: Named,
    /// What the arrays are called behind the places that the code at hand is behind.
    called: FxMap<VarId, VarId>,
    numbers: Numbers,
    /// How many of the old code's instructions come before the one at hand.
    before: u32,
    places: Vec<(Slot, u32)>,
}

impl Emptying<'_> {
    fn c_fn(&self, f: &Name) -> Option<CFn> {
        (self.sigs)(f)?.c_fn
    }

    /// Which element `i` reads, at an index that's a `Nat`.
    fn read(&self, i: &Instr) -> Option<(VarId, Element)> {
        let Instr::Vdecl(x, _, Expr::Fap(f, ys)) = i else {
            return None;
        };
        let Some(CFn::Array(op)) = self.c_fn(f) else {
            return None;
        };
        match (op, &ys[..]) {
            // (one that asks for the index is given what stands for an element that isn't there first)
            (ArrayOp::Get | ArrayOp::GetBorrowed, &[Arg::Erased, _, Arg::Var(g), Arg::Var(k)])
            | (
                ArrayOp::FGet | ArrayOp::FGetBorrowed,
                &[Arg::Erased, Arg::Var(g), Arg::Var(k), ..],
            ) => Some((*x, Element { g, k })),
            _ => None,
        }
    }

    fn write<'b>(&self, i: &'b Instr) -> Option<Write<'b>> {
        let Instr::Vdecl(_, _, Expr::Fap(f, ys)) = i else {
            return None;
        };
        let (g, k, value) = own::write(f, ys, self.sigs)?;
        let to = Element { g, k };
        Some(Write { f, ys, to, value })
    }

    /// Goes over `b` for the elements that its variables may hold, until no more are found.
    fn find(&mut self, b: &FnBody) {
        let had = self.elements.len();
        let mut todo = vec![b];
        while let Some(b) = todo.pop() {
            for i in &b.instrs {
                if let Some((x, of)) = self.read(i) {
                    self.elements.insert(x, of);
                }
            }
            if let Terminal::Jmp(j, ys) = &b.term
                && let Some((ps, _)) = self.code.get(j)
            {
                for (p, y) in ps.iter().zip(ys) {
                    if let Arg::Var(y) = y
                        && let Some(of) = self.elements.get(y).copied()
                    {
                        self.elements.entry(p.x).or_insert(of);
                    }
                }
            }
            todo.extend(b.inner());
        }
        if self.elements.len() > had {
            self.find(b);
        }
    }

    /// One of the writes to that slot in this piece, if it names the array nowhere else, and no join point outside of it that it jumps to does.
    fn written<'b>(&self, piece: At<'b>, to: Element) -> Option<Write<'b>> {
        let mut out = Vec::new();
        let mut own = FxSet::default();
        let mut write = None;
        let mut writes = 0;
        let mut todo = vec![piece];
        while let Some((instrs, term)) = todo.pop() {
            for i in instrs {
                match (i, self.write(i)) {
                    (Instr::Jdecl(j, ..), _) => _ = own.insert(*j),
                    (_, Some(w)) if w.to == to && w.value != Arg::Var(to.g) => {
                        write = Some(w);
                        writes += 1;
                        // (nearly always nobody else names it)
                        if self.behind(to.g) == writes {
                            return write;
                        }
                    }
                    _ if names((std::slice::from_ref(i), &Terminal::Unreachable), to.g) => {
                        return None;
                    }
                    _ => {}
                }
            }
            if let Terminal::Jmp(j, _) = term {
                out.push(*j);
            }
            if names((&[], term), to.g) && !matches!(term, Terminal::Case { x, .. } if *x != to.g) {
                return None;
            }
            todo.extend(inner((instrs, term)).map(at));
        }
        while let Some(j) = out.pop() {
            if own.insert(j) {
                let (_, b) = self.code.get(&j)?;
                if names(at(b), to.g) {
                    return None;
                }
                let mut todo = vec![b];
                while let Some(b) = todo.pop() {
                    if let Terminal::Jmp(j, _) = &b.term {
                        out.push(*j);
                    }
                    todo.extend(b.inner());
                }
            }
        }
        write
    }

    /// How often `x` is named that wasn't gone over yet.
    fn behind(&self, x: VarId) -> u32 {
        let of = |n: &Named| n.get(&x).copied().unwrap_or(0);
        of(&self.named) - of(&self.passed)
    }

    /// The elements that `i` goes by who holds them, and by which names: it asks that itself, or gives them to somebody who may.
    fn goes_by(&self, i: &Instr) -> Vec<(VarId, Element)> {
        let mut found = Vec::new();
        let mut it = |x: &VarId| found.extend(self.elements.get(x).map(|of| (*x, *of)));
        match i {
            Instr::Vdecl(_, _, Expr::IsShared(x) | Expr::Reset(_, x)) => it(x),
            Instr::Vdecl(_, _, Expr::Ap(_, ys)) => ys.iter().for_each(|y| match y {
                Arg::Var(y) => it(y),
                Arg::Erased => {}
            }),
            Instr::Vdecl(_, _, Expr::Fap(f, ys)) => {
                let Some(sig) = (self.sigs)(f) else {
                    return found;
                };
                let mut objects = sig.params.iter().zip(ys).filter(|(p, _)| is_obj(&p.ty));
                let mut given = |(p, y): (&Param, &Arg)| match y {
                    Arg::Var(y) if !p.borrow => it(y),
                    _ => {}
                };
                match sig.c_fn.map(CFn::counts) {
                    // (it changes the first one, and puts the others into that)
                    Some(Counts::Changes { .. }) => objects.next().into_iter().for_each(given),
                    Some(Counts::Nothing { .. } | Counts::Lends(_) | Counts::Makes) => {}
                    Some(Counts::Something) | None => objects.for_each(&mut given),
                }
            }
            _ => {}
        }
        found
    }

    /// Whether anything in this piece goes by who holds that element.
    fn anything((instrs, term): At, goes_by: &dyn Fn(&Instr) -> bool) -> bool {
        instrs.iter().any(goes_by) || inner((instrs, term)).any(|b| Self::anything(at(b), goes_by))
    }

    /// Which slot to empty where this piece begins: the last place for it is before what goes by who holds the element, and before a join point that writes it.
    fn place<'b>(&self, piece: At<'b>, known: &Known) -> Option<(Element, Write<'b>)> {
        let (i, behind) = piece.0.split_first()?;
        let asks = matches!(i, Instr::Vdecl(_, _, Expr::IsShared(_) | Expr::Reset(..)));
        // (what's named again once it's given away is there because the slot holds it, or is held by somebody else)
        let here = |x: VarId| {
            let mut n = 0;
            i.uses(&mut |y| n += u32::from(y == x));
            n
        };
        let gone = |x: &VarId| asks || self.behind(*x) == here(*x) || !names((behind, piece.1), *x);
        let given = self.goes_by(i).into_iter().filter(|(x, _)| gone(x));
        let mut now: Vec<Element> = given.map(|(_, of)| of).collect();
        if let Instr::Jdecl(_, _, b) = i {
            let own = known.owned().filter_map(|x| self.elements.get(&x));
            let last = own.filter(|of| {
                let goes_by = |i: &Instr| self.goes_by(i).iter().any(|(_, by)| by == *of);
                names(at(b), of.g) && Self::anything(piece, &goes_by)
            });
            now.extend(last);
        }
        // (one whose array has another name here was emptied)
        let mut now = now
            .into_iter()
            .filter(|of| !self.called.contains_key(&of.g));
        now.find_map(|of| Some((of, self.written(piece, of)?)))
    }

    /// What `x` is called here.
    fn now(&self, x: VarId) -> VarId {
        self.called.get(&x).copied().unwrap_or(x)
    }

    /// What an instruction or an end names that has another name here.
    fn renamed(&self, uses: &dyn Fn(&mut dyn FnMut(VarId))) -> Option<Rename<'static>> {
        let mut these = Vec::new();
        uses(&mut |x| these.extend(self.called.get(&x).map(|e| (x, *e))));
        (!these.is_empty()).then(|| Rename::in_place(these))
    }

    fn body(&mut self, (instrs, term): At, mut known: Known) -> FnBody {
        let mut out = Vec::with_capacity(instrs.len());
        for (k, i) in instrs.iter().enumerate() {
            let rest = (&instrs[k..], term);
            if self.places.len() < MOST
                && let Some((of, write)) = self.place(rest, &known)
                && (self.may)(self.before)
                && let Some((slot, asks)) = self.emptied(of, write)
            {
                self.places.push((slot, self.before));
                let had = self.called.insert(of.g, slot.e);
                let rest = self.body(rest, known);
                match had {
                    Some(e) => self.called.insert(of.g, e),
                    None => self.called.remove(&of.g),
                };
                let param = Param {
                    x: slot.e,
                    borrow: false,
                    ty: IrType::Object,
                };
                out.push(Instr::Jdecl(slot.j, vec![param], rest));
                out.extend(asks.instrs);
                let term = asks.term;
                return FnBody { instrs: out, term };
            }
            self.before += 1;
            if let Instr::Jdecl(j, ps, jb) = i {
                let there = self.entries.get(j).cloned().unwrap_or_default();
                let jb = self.body(at(jb), there);
                out.push(Instr::Jdecl(*j, ps.clone(), jb));
            } else {
                known.step(i, self.sigs);
                let new = self.renamed(&|f| i.uses(f));
                out.push(new.map_or_else(|| i.clone(), |mut r| r.instr(i)));
            }
            i.uses(&mut |x| note(&mut self.passed, x));
        }
        term.uses(&mut |x| note(&mut self.passed, x));
        let term = match term {
            Terminal::Case { tid, x, x_ty, alts } => {
                let x = self.now(*x);
                let mut to = |b: &FnBody| self.body(at(b), known.clone());
                let alts = alts.iter().map(|a| match a {
                    Alt::Ctor(c, b) => Alt::Ctor(c.clone(), to(b)),
                    Alt::Default(b) => Alt::Default(to(b)),
                });
                Terminal::Case {
                    tid: tid.clone(),
                    x,
                    x_ty: x_ty.clone(),
                    alts: alts.collect(),
                }
            }
            t => {
                let new = self.renamed(&|f| t.uses(f));
                new.map_or_else(|| t.clone(), |mut r| r.term(t))
            }
        };
        FnBody { instrs: out, term }
    }

    /// The place where that slot is emptied, which `write` writes behind it, and what it asks and does.
    fn emptied(&mut self, of: Element, write: Write) -> Option<(Slot, FnBody)> {
        let (g, k) = (self.now(of.g), self.now(of.k));
        let c_fn = |f: Name, op| (self.c_fn(&f) == Some(op)).then_some(f);
        let size = c_fn(
            Name::from(name!("Array.size")),
            CFn::Array(ArrayOp::GetSize),
        )?;
        let less = c_fn(Name::from(name!("Nat.decLt")), CFn::Nat(NatOp::DecLt))?;
        let call = |f: &Name, xs: &[VarId]| {
            let sig = (self.sigs)(f)?;
            let mut xs = xs.iter();
            let ys = sig.params.iter().map(|p| match p.ty {
                IrType::Erased | IrType::Void => Arg::Erased,
                _ => xs.next().map_or(Arg::Erased, |x| Arg::Var(*x)),
            });
            Some((sig.ret.clone(), Expr::Fap(f.clone(), ys.collect())))
        };
        let [e, f, n, c, z, new] = [(); 6].map(|()| self.numbers.var());
        let ((size_ty, size), (less_ty, less)) = (call(&size, &[g])?, call(&less, &[k, n])?);
        let j = self.numbers.jp();
        let mut ys = write.ys.to_vec();
        ys[1..4].copy_from_slice(&[g, k, z].map(Arg::Var));
        let to = |instrs, x| FnBody {
            instrs,
            term: Terminal::Jmp(j, vec![Arg::Var(x)]),
        };
        let empty = vec![
            Instr::Vdecl(
                z,
                IrType::Tagged,
                Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0)),
            ),
            Instr::Vdecl(new, IrType::Object, Expr::Fap(write.f.clone(), ys)),
        ];
        let alone = FnBody {
            instrs: vec![
                Instr::Vdecl(n, size_ty, size),
                Instr::Vdecl(c, less_ty, less),
            ],
            term: asks(c, to(Vec::new(), g), to(empty, new)),
        };
        let asks = FnBody {
            instrs: vec![Instr::Vdecl(f, IrType::UInt8, Expr::IsShared(g))],
            term: asks(f, alone, to(Vec::new(), g)),
        };
        Some((Slot { j, g, e, k }, asks))
    }
}

/// The most places in one function: each is another join point, and with too many ways between them the check says no to all.
const MOST: usize = 400;

/// `d` with that, and the places, each with the number of the old code's instruction that it's before. `may`: whether that may be done before the instruction of that number.
pub fn emptied(
    d: &Decl,
    sigs: &Sigs,
    may: &dyn Fn(u32) -> bool,
) -> Option<(Decl, Vec<(Slot, u32)>)> {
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
    // (nearly every function ends here)
    let [reads, writes] = slots(body);
    if reads.is_disjoint(&writes) {
        return None;
    }
    let code = Names::of(params, body);
    let mut e = Emptying {
        sigs,
        may,
        code: &code,
        entries: FxMap::default(),
        elements: FxMap::default(),
        named: Named::default(),
        passed: Named::default(),
        called: FxMap::default(),
        numbers: Numbers::after(params, body),
        before: 0,
        places: Vec::new(),
    };
    e.find(body);
    if e.elements.is_empty() {
        return None;
    }
    note_all(body, &mut e.named);

    let mut known = Known::default();
    known.params(params);
    e.entries = entries(&code, sigs, body, known.clone());
    let new = e.body(at(body), known);
    if e.places.is_empty() {
        return None;
    }
    let new = Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: new,
        info: e.numbers.note(info),
    };
    Some((new, e.places))
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::opt::own::{Placed, Sig, sig, taken};
    use crate::types::{DeclInfo, ExternEntry, Signature};
    use IrType::{Erased, Object, TObject, Tagged, UInt8};
    use std::rc::Rc;
    use std::sync::Arc;

    fn params(of: &[(bool, IrType)]) -> Vec<Param> {
        let param = |(k, (borrow, ty)): (usize, &(bool, IrType))| Param {
            x: k as VarId + 1,
            borrow: *borrow,
            ty: ty.clone(),
        };
        of.iter().enumerate().map(param).collect()
    }

    /// `T.f x_1 @&x_2 @&x_3`, an array, an index and what stands for an element that isn't there; `T.g x_1 x_2`, an array or a string and a value; of the others `T.looks` borrows
    /// what it's given, and `T.keeps` and `T.pair` take it; and Lean's own.
    pub(in crate::opt) fn sigs(f: &Name) -> Option<Rc<Sig>> {
        let c = |symbol: &str, of: &[(bool, IrType)], ty| {
            let all = Name::from_dotted("all");
            let d = Decl::Extern {
                name: f.clone(),
                params: params(of),
                ty,
                ext: vec![ExternEntry::Standard(all, symbol.to_string())],
            };
            Rc::new(sig(&Signature::new(Arc::new(d), |_| true)))
        };
        let nothing = || (false, Erased);
        let given = |ty| (false, ty);
        let lent = |ty| (true, ty);
        Some(match f.to_string().as_str() {
            "Array.get!InternalBorrowed" => {
                let of = [nothing(), lent(TObject), lent(Object), lent(TObject)];
                c("lean_array_get_borrowed", &of, TObject)
            }
            "Array.set!" => {
                let of = [nothing(), given(Object), lent(TObject), given(TObject)];
                c("lean_array_set", &of, Object)
            }
            "Array.size" => c("lean_array_get_size", &[nothing(), lent(Object)], Tagged),
            "Nat.decLt" => c("lean_nat_dec_lt", &[lent(TObject), lent(TObject)], UInt8),
            "Array.push" => {
                let of = [nothing(), given(Object), given(TObject)];
                c("lean_array_push", &of, Object)
            }
            "String.append" => c("lean_string_append", &[given(Object), lent(Object)], Object),
            "String.length" => c("lean_string_length", &[lent(Object)], Tagged),
            "T.f" => own(&[given(Object), lent(TObject), lent(TObject)]),
            "T.g" => own(&[given(Object), given(TObject)]),
            "T.pair" => own(&[given(TObject), given(TObject)]),
            "T.looks" => own(&[lent(TObject)]),
            _ => own(&[given(TObject)]),
        })
    }

    fn own(of: &[(bool, IrType)]) -> Rc<Sig> {
        let d = Decl::Fdecl {
            name: Name::from_dotted("T.own"),
            params: params(of),
            ty: TObject,
            body: FnBody {
                instrs: Vec::new(),
                term: Terminal::Unreachable,
            },
            info: DeclInfo::default(),
        };
        Rc::new(sig(&Signature::new(Arc::new(d), |_| false)))
    }

    /// `let x := f ys`; 0 is nothing.
    pub(in crate::opt) fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        let f = Name::from_dotted(f);
        let ty = sigs(&f).expect("one of these").ret.clone();
        let arg = |y: &VarId| match y {
            0 => Arg::Erased,
            y => Arg::Var(*y),
        };
        Instr::Vdecl(x, ty, Expr::Fap(f, ys.iter().map(arg).collect()))
    }

    pub(in crate::opt) fn count(x: VarId) -> Instr {
        let (n, check, persistent) = (1, true, false);
        Instr::Inc {
            x,
            n,
            check,
            persistent,
        }
    }

    pub(in crate::opt) fn release(x: VarId) -> Instr {
        let (n, check, persistent) = (1, true, false);
        Instr::Dec {
            x,
            n,
            check,
            persistent,
        }
    }

    fn write(x: VarId, g: VarId, k: VarId, y: VarId) -> Instr {
        call(x, "Array.set!", &[0, g, k, y])
    }

    fn read(x: VarId, g: VarId, k: VarId) -> Instr {
        call(x, "Array.get!InternalBorrowed", &[0, 3, g, k])
    }

    /// One of `sigs`, with this code.
    pub(in crate::opt) fn defined(name: &str, instrs: Vec<Instr>, term: Terminal) -> Decl {
        let name = Name::from_dotted(name);
        Decl::Fdecl {
            params: sigs(&name).expect("one of these").params.clone(),
            name,
            ty: Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        }
    }

    /// `T.f x_1 @&x_2 @&x_3 := let x_4 := x_1[x_2]!; inc x_4; let x_5 := T.keeps x_4; …`
    fn function(then: &[Instr], term: Terminal) -> Decl {
        let row = [read(4, 1, 2), count(4), call(5, "T.keeps", &[4])];
        defined("T.f", [&row, then].concat(), term)
    }

    pub(in crate::opt) fn ret(x: VarId) -> Terminal {
        Terminal::Ret(Arg::Var(x))
    }

    fn body(d: &mut Decl) -> &mut FnBody {
        match d {
            Decl::Fdecl { body, .. } => body,
            Decl::Extern { .. } => unreachable!(),
        }
    }

    fn made(old: &Decl) -> Option<(Decl, Vec<(Slot, u32)>)> {
        emptied(old, &sigs, &|_| true)
    }

    fn says(old: &Decl, new: &Decl, slots: &[Slot]) -> Result<(), String> {
        let slots = slots.to_vec();
        let placed = Placed {
            slots,
            ..Placed::default()
        };
        taken(old, new, &placed, &sigs).0
    }

    const SLOT: Slot = Slot {
        j: 9,
        g: 1,
        e: 20,
        k: 2,
    };

    /// What's asked, how long the array is, whether the index lies in it, the 0 and the array with that, and what the four jumps give the join point.
    type Asks = ([Instr; 5], [VarId; 3]);

    fn right() -> Asks {
        let zero = Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0));
        let asks = [
            Instr::Vdecl(21, UInt8, Expr::IsShared(1)),
            call(22, "Array.size", &[0, 1]),
            call(23, "Nat.decLt", &[2, 22]),
            Instr::Vdecl(24, Tagged, zero),
            write(25, 1, 2, 24),
        ];
        (asks, [1, 25, 1])
    }

    /// `old` with the place `SLOT` before the row is given away, which asks and does this.
    fn by_hand(old: &Decl, ([shared, size, less, zero, set], [out, to, kept]): Asks) -> Decl {
        let mut new = old.clone();
        let b = body(&mut new);
        let rest = FnBody {
            instrs: b.instrs.split_off(2),
            term: b.term.clone(),
        };
        let e = Param {
            x: SLOT.e,
            borrow: false,
            ty: Object,
        };
        let rest = Rename::in_place([(SLOT.g, SLOT.e)]).body(&rest);
        b.instrs
            .extend([Instr::Jdecl(SLOT.j, vec![e], rest), shared]);
        let jump = |instrs, x| FnBody {
            instrs,
            term: Terminal::Jmp(SLOT.j, vec![Arg::Var(x)]),
        };
        let alone = FnBody {
            instrs: vec![size, less],
            term: asks(23, jump(Vec::new(), out), jump(vec![zero, set], to)),
        };
        b.term = asks(21, alone, jump(Vec::new(), kept));
        new
    }

    /// spec 015 FR126, spec 048 FR22: a slot is emptied before the row that was in it is given away, where nobody reads it from there on before it's written: whether others are
    /// called meanwhile, or the write stands in a join point.
    #[test]
    fn a_slot_that_is_written_before_anybody_reads_it_is_emptied() {
        let write = || write(8, 1, 2, 5);
        let old = function(&[write()], ret(8));
        assert_eq!(says(&old, &by_hand(&old, right()), &[SLOT]), Ok(()));
        let long = [call(6, "T.looks", &[3]), release(6), write()];
        let long = function(&long, ret(8));
        // (the row's new value is the join point's parameter)
        let mut joined = function(&[], Terminal::Jmp(3, vec![Arg::Var(5)]));
        let to = FnBody {
            instrs: vec![super::tests::write(8, 1, 2, 6)],
            term: ret(8),
        };
        let row = Param {
            x: 6,
            borrow: false,
            ty: TObject,
        };
        body(&mut joined)
            .instrs
            .insert(2, Instr::Jdecl(3, vec![row], to));
        for old in [old, long, joined] {
            let (new, places) = made(&old).expect("a place");
            let [(slot @ Slot { g: 1, k: 2, .. }, 2)] = places[..] else {
                panic!("{places:?}: {new}");
            };
            assert_eq!(says(&old, &new, &[slot]), Ok(()), "{new}");
        }
    }

    /// Each reason to leave the slot as it is: it's read again, or one that may be the same, or nobody writes it, or another one is written; or the array is looked at, asked for its
    /// length, counted, kept or returned before the write. The pass doesn't propose it, and the check refuses it.
    #[test]
    fn a_slot_that_somebody_may_read_stays() {
        let look = |x| [call(7, "T.looks", &[x]), release(7)];
        let write = || write(8, 1, 2, 5);
        let cases: [(&str, Vec<Instr>, Terminal); 9] = [
            (
                "read again",
                [&[read(6, 1, 2)][..], &look(6), &[write()]].concat(),
                ret(8),
            ),
            (
                "one that may be the same",
                [&[read(6, 1, 3)][..], &look(6), &[write()]].concat(),
                ret(8),
            ),
            (
                "given to one that looks",
                [&look(1)[..], &[write()]].concat(),
                ret(8),
            ),
            (
                "asked for its length",
                vec![call(6, "Array.size", &[0, 1]), write()],
                ret(8),
            ),
            (
                "counted",
                vec![count(1), call(6, "T.keeps", &[1]), release(6), write()],
                ret(8),
            ),
            ("kept", vec![release(5), call(6, "T.keeps", &[1])], ret(6)),
            ("returned", vec![release(5)], ret(1)),
            ("another one", vec![super::tests::write(8, 1, 3, 5)], ret(8)),
            (
                "behind the write",
                vec![write(), count(4), release(4)],
                ret(8),
            ),
        ];
        for (what, then, term) in cases {
            let old = function(&then, term);
            assert!(made(&old).is_none(), "{what}: {old}");
            let new = by_hand(&old, right());
            assert!(says(&old, &new, &[SLOT]).is_err(), "{what}: {new}");
        }
    }

    /// Each mistake that a pass could make in a place, each for itself: another array asked, or none; the length of another one, or compared the other way round; another slot written,
    /// or another array, or something else than a 0; the arrays of the three ways exchanged; the array named as before behind the place; and a place that isn't told of, or told of wrong.
    #[test]
    fn a_place_that_empties_another_slot_is_refused() {
        let old = function(&[write(8, 1, 2, 5)], ret(8));
        let new = by_hand(&old, right());
        assert_eq!(says(&old, &new, &[SLOT]), Ok(()));
        let one = Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(1));
        let wrong: [(usize, Instr); 10] = [
            (0, Instr::Vdecl(21, UInt8, Expr::IsShared(4))),
            (
                0,
                Instr::Vdecl(21, UInt8, Expr::Lit(LitVal::Num(Nat::Small(0)), LitObj(0))),
            ),
            (1, call(22, "Array.size", &[0, 4])),
            (
                1,
                Instr::Vdecl(22, Tagged, Expr::Lit(LitVal::Num(Nat::Small(9)), LitObj(9))),
            ),
            (2, call(23, "Nat.decLt", &[22, 2])),
            (2, call(23, "Nat.decLt", &[2, 3])),
            (3, Instr::Vdecl(24, Tagged, one)),
            (4, write(25, 1, 3, 24)),
            (4, write(25, 1, 22, 24)),
            (4, write(25, 1, 2, 4)),
        ];
        for (k, i) in wrong {
            let mut asks = right();
            asks.0[k] = i;
            let new = by_hand(&old, asks);
            assert!(says(&old, &new, &[SLOT]).is_err(), "{new}");
        }
        for to in [[25, 1, 1], [1, 1, 1], [1, 25, 4], [4, 25, 1]] {
            let new = by_hand(&old, (right().0, to));
            assert!(says(&old, &new, &[SLOT]).is_err(), "{new}");
        }
        let mut other = new.clone();
        if let Instr::Jdecl(_, _, b) = &mut body(&mut other).instrs[2] {
            *b = Rename::in_place([(SLOT.e, SLOT.g)]).body(b);
        }
        assert!(says(&old, &other, &[SLOT]).is_err(), "{other}");
        let told = [
            Slot { g: 4, ..SLOT },
            Slot { k: 3, ..SLOT },
            Slot { e: 1, ..SLOT },
            Slot { j: 8, ..SLOT },
        ];
        for slot in told {
            assert!(says(&old, &new, &[slot]).is_err(), "{slot:?}");
        }
        assert!(says(&old, &new, &[]).is_err());
    }
}
