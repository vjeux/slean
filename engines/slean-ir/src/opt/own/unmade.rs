//! spec 048 FR25: whether a function that doesn't make some of its closures does what it did: `proofs/ir-ownership/Own/Unmade.lean` in Rust. What the proof says of a program some
//! of whose functions are changed as it accepts (`Own.unmade_ok`): whatever a call does, it did before, with the same result and the same objects, in as many steps.
//!
//! A closure that the function uses once on each way needn't be made. In the place of the use stands what the closure would have done: a call of its function with what it holds
//! and the arguments, a release of what it holds, or, where it's given to a function, a call of a copy of that one which takes what the closure holds in its place.
//!
//! Both codes are read side by side, in the order of the jumps. At most one such closure waits at a time.

use super::*;
use std::collections::BTreeMap;

/// A closure that isn't made (`Own.Clo`): the variable that has it in the old code, its function, and the variables that have what it holds in the new one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Closure {
    pub x: VarId,
    pub f: Name,
    pub holds: Vec<VarId>,
}

/// A copy of the function `of` (`Own.Spec`), which has for its parameter `at` a closure of `f` that holds so many values: `name` takes these values there.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Copied {
    pub of: Name,
    pub at: usize,
    pub f: Name,
    pub holds: usize,
    pub name: Name,
}

/// The certificate: what Lean's version is told (`Own.Unm`) of a function that leaves closures out.
#[derive(Clone, Debug, Default)]
pub struct LeftOut {
    /// The variables that the two codes don't have in common.
    out: BTreeSet<VarId>,
    /// The join points that are entered while a closure waits, with which.
    waits: BTreeMap<JoinPointId, Closure>,
    /// Every copy that there is.
    copies: Vec<Copied>,
    /// Of a copy: the parameter of the old code that it lacks.
    lacks: Option<VarId>,
}

impl LeftOut {
    /// As `UnmadeReading.lean` reads it, a name written by `word`. `copy`: of which copy it is, and that one's code.
    pub fn text(&self, copy: Option<(&Copied, &Decl)>, word: &dyn Fn(&Name) -> String) -> String {
        let vars = |xs: &[VarId]| {
            let each = xs.iter().map(|x| format!(" {x}"));
            format!("{}{}", xs.len(), each.collect::<String>())
        };
        let copy = copy.and_then(|(c, new)| {
            let holds = new.params().get(c.at..c.at + c.holds)?;
            let holds: Vec<VarId> = holds.iter().map(|p| p.x).collect();
            Some(format!(
                "copy {} {} {} {}",
                c.at,
                self.lacks?,
                word(&c.f),
                vars(&holds)
            ))
        });
        let copy = copy.unwrap_or_else(|| "no".into());
        let out: Vec<VarId> = self.out.iter().copied().collect();
        let waits = (self.waits.iter())
            .map(|(j, q)| format!(" {j} {} {} {}", q.x, word(&q.f), vars(&q.holds)));
        let copies = self.copies.iter().map(|c| {
            let (of, f, name) = (word(&c.of), word(&c.f), word(&c.name));
            format!(" {of} {} {f} {} {name}", c.at, c.holds)
        });
        let (waits, copies) = (waits.collect::<String>(), copies.collect::<String>());
        let [n, m] = [self.waits.len(), self.copies.len()];
        format!("{copy} {} {n}{waits} {m}{copies}", vars(&out))
    }
}

/// What stands in the new code for the use `i` of the closure `q` (`Own.Unm.use`); `None` if it's no such use. `takes`: how many arguments its function takes, if that may be called;
/// `copy`: the name of the copy of a function that's given the closure as the argument of that number.
pub fn stands_for(
    q: &Closure,
    i: &Instr,
    takes: Option<usize>,
    copy: &dyn Fn(&Name, usize) -> Option<Name>,
) -> Option<Vec<Instr>> {
    let names = |ys: &[Arg]| ys.contains(&Arg::Var(q.x));
    let holds = || q.holds.iter().map(|x| Arg::Var(*x));
    match i {
        Instr::Dec { x, n: 1, .. } if *x == q.x => {
            let release = |x: &VarId| Instr::Dec {
                x: *x,
                n: 1,
                check: true,
                persistent: false,
            };
            // (as the runtime goes through a closure that it frees)
            Some(q.holds.iter().rev().map(release).collect())
        }
        Instr::Vdecl(y, t, Expr::Ap(f, ys))
            if *f == q.x && !names(ys) && takes == Some(q.holds.len() + ys.len()) =>
        {
            let all = holds().chain(ys.iter().copied()).collect();
            let call = Expr::Fap(q.f.clone(), all);
            Some(vec![Instr::Vdecl(*y, t.clone(), call)])
        }
        Instr::Vdecl(y, t, Expr::Fap(g, ys)) => {
            let at = ys.iter().position(|y| *y == Arg::Var(q.x))?;
            if names(&ys[at + 1..]) {
                return None;
            }
            let mut all = ys.clone();
            all.splice(at..=at, holds());
            let call = Expr::Fap(copy(g, at)?, all);
            Some(vec![Instr::Vdecl(*y, t.clone(), call)])
        }
        _ => None,
    }
}

/// Whether applying a closure of a function with these parameters and this result is calling it: it takes objects that it owns, one by one, and gives one (spec 046 FR17). (What's erased is no
/// object for the proof, and a closure may hold one there.)
pub fn is_a_closures(params: &[Param], ret: &IrType) -> bool {
    let object = |t: &IrType| !t.is_scalar() && !matches!(t, IrType::Erased | IrType::Void);
    params.len() <= crate::abi::LEAN_CLOSURE_MAX_ARGS
        && object(ret)
        && params.iter().all(|p| !p.borrow && object(&p.ty))
}

type Code<'a> = (&'a [Instr], &'a Terminal);

fn code(b: &FnBody) -> Code<'_> {
    (&b.instrs, &b.term)
}

/// What is compared.
struct Unmade<'a> {
    sigs: &'a Sigs<'a>,
    told: LeftOut,
    /// The codes of each join point, and what waits where it's entered, if it was seen.
    blocks: FxMap<JoinPointId, (&'a FnBody, &'a FnBody)>,
    entered: FxMap<JoinPointId, Option<Closure>>,
    /// Those that are still to be read.
    next: Vec<JoinPointId>,
    /// The variables that the code names which both have.
    named: FxSet<VarId>,
    /// The functions of closures that are called.
    called: FxSet<Name>,
}

impl<'a> Unmade<'a> {
    /// What stands for the use `i` of `q`, if it's one.
    fn used(&self, q: &Closure, i: &Instr) -> Option<Vec<Instr>> {
        let sig = (self.sigs)(&q.f).filter(|_| !self.is_copy(&q.f));
        let copy = |g: &Name, at: usize| {
            let is = |c: &&Copied| (&c.of, c.at, &c.f, c.holds) == (g, at, &q.f, q.holds.len());
            Some(self.told.copies.iter().find(is)?.name.clone())
        };
        stands_for(q, i, sig.map(|s| s.params.len()), &copy)
    }

    fn is_copy(&self, f: &Name) -> bool {
        self.told.copies.iter().any(|c| c.name == *f)
    }

    /// Code that both have names these.
    fn names(&mut self, uses: impl FnOnce(&mut dyn FnMut(VarId))) {
        uses(&mut |x| _ = self.named.insert(x));
    }

    /// The closure that `i` makes, if it may be left out (`Own.Unm.makes`).
    fn makes(&mut self, i: &Instr) -> Option<Closure> {
        let Instr::Vdecl(x, t, Expr::Pap(f, ys)) = i else {
            return None;
        };
        let holds: Option<Vec<VarId>> = ys.iter().map(Arg::var).collect();
        let holds = holds.filter(|_| is_obj(t))?;
        self.names(|see| holds.iter().copied().for_each(see));
        self.told.out.insert(*x);
        Some(Closure {
            x: *x,
            f: f.clone(),
            holds,
        })
    }

    /// Whether the new code does what the old one does, where the closure `on` waits (`Own.Unm.walk`).
    fn walk(&mut self, mut on: Option<Closure>, old: Code<'a>, new: Code<'a>) -> Res<()> {
        let mut js = new.0;
        for i in old.0 {
            if let Some(q) = &on
                && let Some(now) = self.used(q, i)
            {
                js = (js.strip_prefix(&now[..]))
                    .ok_or("something else stands for the use of a closure")?;
                let x = q.x;
                self.names(|see| {
                    i.uses(&mut |y| {
                        if y != x {
                            see(y)
                        }
                    })
                });
                if matches!(i, Instr::Vdecl(_, _, Expr::Ap(..))) {
                    self.called.insert(q.f.clone());
                }
                on = None;
                continue;
            }
            if on.is_none() && js.first() != Some(i) && !matches!(i, Instr::Jdecl(..)) {
                on = Some(self.makes(i).ok_or("another instruction")?);
                continue;
            }
            let (j, rest) = js.split_first().ok_or("the new code ends before")?;
            self.stays(on.as_ref(), i, j)?;
            js = rest;
        }
        match js {
            [] => self.ends(on, old.1, new.1),
            _ => Err("the new code goes on".into()),
        }
    }

    /// Whether `i` is `j`, and has nothing to do with what waits (`Own.Unm.stays`, `same`).
    fn stays(&mut self, on: Option<&Closure>, i: &'a Instr, j: &'a Instr) -> Res<()> {
        if let (Instr::Jdecl(j, ps, b), Instr::Jdecl(k, qs, c)) = (i, j) {
            if self.blocks.insert(*j, (b, c)).is_some() {
                return Err(format!("block_{j} is bound twice"));
            }
            return match (j, ps) == (k, qs) {
                true => Ok(()),
                false => Err("another join point".into()),
            };
        }
        if i != j {
            return Err("another instruction".into());
        }
        self.names(|see| i.uses(see));
        match i {
            Instr::Vdecl(x, ..) if !on.is_none_or(|q| is_apart(q, *x)) => {
                Err(format!("x_{x} is bound again"))
            }
            Instr::Vdecl(_, _, Expr::Fap(f, _)) if self.is_copy(f) => {
                Err(format!("{f} is called in both"))
            }
            _ => Ok(()),
        }
    }

    fn ends(&mut self, on: Option<Closure>, t: &'a Terminal, u: &'a Terminal) -> Res<()> {
        self.names(|see| t.uses(see));
        match (t, u) {
            (Terminal::Ret(_), Terminal::Ret(_)) if t == u => match on {
                None => Ok(()),
                Some(q) => Err(format!("x_{} isn't used", q.x)),
            },
            (Terminal::Jmp(j, _), Terminal::Jmp(..)) if t == u => {
                if let Some(there) = self.entered.get(j) {
                    return match *there == on {
                        true => Ok(()),
                        false => Err(format!("another closure waits at block_{j}")),
                    };
                }
                if let Some(q) = &on {
                    self.told.waits.insert(*j, q.clone());
                }
                self.entered.insert(*j, on);
                self.next.push(*j);
                Ok(())
            }
            (
                Terminal::Case { tid, x, x_ty, alts },
                Terminal::Case {
                    tid: tid2,
                    x: v,
                    x_ty: v_ty,
                    alts: alts2,
                },
            ) if (tid, x, x_ty, alts.len()) == (tid2, v, v_ty, alts2.len()) => {
                for (a, b) in alts.iter().zip(alts2) {
                    match (a, b) {
                        (Alt::Ctor(c, _), Alt::Ctor(d, _)) if c == d => {}
                        (Alt::Default(_), Alt::Default(_)) => {}
                        _ => return Err("another alternative".into()),
                    }
                    self.walk(on.clone(), code(a.body()), code(b.body()))?;
                }
                Ok(())
            }
            (Terminal::Unreachable, Terminal::Unreachable) => Ok(()),
            _ => Err("another end".into()),
        }
    }

    /// The whole code, where `on` waits at its beginning (`Own.Unm.blocksOk` and `walk`).
    fn all(&mut self, on: Option<Closure>, old: &'a FnBody, new: &'a FnBody) -> Res<()> {
        self.walk(on, code(old), code(new))?;
        loop {
            // (one that nothing jumps to is code, too)
            while let Some(j) = self.next.pop() {
                let (b, c) = *(self.blocks.get(&j)).ok_or_else(|| format!("no block {j}"))?;
                let on = self.entered[&j].clone();
                self.walk(on, code(b), code(c))?;
            }
            let left = self.blocks.keys().filter(|j| !self.entered.contains_key(j));
            let Some(j) = left.min().copied() else { break };
            self.entered.insert(j, None);
            self.next.push(j);
        }
        if let Some(x) = self.told.out.iter().find(|x| self.named.contains(x)) {
            return Err(format!("x_{x} is used where it isn't any more"));
        }
        if !blocks_apart(self, old) {
            return Err("what a closure holds is bound again".into());
        }
        let is_called_so =
            |f: &&Name| (self.sigs)(f).is_some_and(|s| is_a_closures(&s.params, &s.ret));
        match self.called.iter().find(|f| !is_called_so(f)) {
            Some(f) => Err(format!("{f} isn't called like a closure")),
            None => Ok(()),
        }
    }
}

/// Whether `x` is neither the closure's variable nor one of those that have what it holds (`Own.Unm.apart`).
fn is_apart(q: &Closure, x: VarId) -> bool {
    q.x != x && !q.holds.contains(&x)
}

fn start<'a>(copies: &[Copied], sigs: &'a Sigs<'a>) -> Unmade<'a> {
    Unmade {
        sigs,
        told: LeftOut {
            copies: copies.to_vec(),
            ..LeftOut::default()
        },
        blocks: FxMap::default(),
        entered: FxMap::default(),
        next: Vec::new(),
        named: FxSet::default(),
        called: FxSet::default(),
    }
}

/// The parameters of a join point leave alone what waits where it's entered.
fn blocks_apart(c: &Unmade, b: &FnBody) -> bool {
    let mut all = vec![b];
    while let Some(b) = all.pop() {
        for i in &b.instrs {
            if let Instr::Jdecl(j, ps, _) = i
                && let Some(Some(q)) = c.entered.get(j)
                && !ps.iter().all(|p| is_apart(q, p.x))
            {
                return false;
            }
        }
        all.extend(b.inner());
    }
    true
}

/// Whether `new` does what `old` does, of whose closures it doesn't make some (`Own.Unm.ok`), and what was found on the way. `copies`: every copy that the program has.
pub(in crate::opt) fn unmade(
    old: &Decl,
    new: &Decl,
    copies: &[Copied],
    sigs: &Sigs,
) -> (Res<()>, LeftOut) {
    let (Decl::Fdecl { body, .. }, Decl::Fdecl { body: now, .. }) = (old, new) else {
        return (Err("no code".into()), LeftOut::default());
    };
    let mut c = start(copies, sigs);
    let said = c.all(None, body, now);
    (said, c.told)
}

/// The same of `new`, the copy `copy` of `old` (`Own.Unm.okCopy`).
pub(in crate::opt) fn unmade_copy(
    old: &Decl,
    new: &Decl,
    copy: &Copied,
    copies: &[Copied],
    sigs: &Sigs,
) -> (Res<()>, LeftOut) {
    let (Decl::Fdecl { body, .. }, Decl::Fdecl { body: now, .. }) = (old, new) else {
        return (Err("no code".into()), LeftOut::default());
    };
    let mut c = start(copies, sigs);
    let Some((true, q)) = given_apart(old, new, copy) else {
        return (Err("other parameters".into()), c.told);
    };
    c.told.lacks = Some(q.x);
    c.told.out.insert(q.x);
    c.told.out.extend(&q.holds);
    let said = c.all(Some(q), body, now);
    (said, c.told)
}

/// The closure that the copy isn't given, and whether its parameters are those of `old` with what that holds in its place.
fn given_apart(old: &Decl, new: &Decl, copy: &Copied) -> Option<(bool, Closure)> {
    let (ps, qs) = (old.params(), new.params());
    let p = ps.get(copy.at)?;
    let holds = qs.get(copy.at..copy.at + copy.holds)?;
    let q = Closure {
        x: p.x,
        f: copy.f.clone(),
        holds: holds.iter().map(|q| q.x).collect(),
    };
    let others = || ps[..copy.at].iter().chain(&ps[copy.at + 1..]);
    let now = qs[..copy.at].iter().chain(&qs[copy.at + copy.holds..]);
    let mut once = FxSet::default();
    let is = others().eq(now)
        && old.result_type() == new.result_type()
        && is_obj(&p.ty)
        && holds.iter().all(|q| is_obj(&q.ty) && once.insert(q.x))
        && others().all(|r| is_apart(&q, r.x))
        && !once.contains(&q.x);
    Some((is, q))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::DeclInfo;
    use IrType::{Object, TObject, UInt8};

    fn param(x: VarId) -> Param {
        let (borrow, ty) = (false, Object);
        Param { x, borrow, ty }
    }

    /// A variable, or `◾` for 0.
    fn args(ys: &[VarId]) -> Vec<Arg> {
        let arg = |y: &VarId| match y {
            0 => Arg::Erased,
            y => Arg::Var(*y),
        };
        ys.iter().map(arg).collect()
    }

    fn n(f: &str) -> Name {
        Name::from_dotted(f)
    }

    fn call(x: VarId, f: &str, ys: &[VarId]) -> Instr {
        Instr::Vdecl(x, Object, Expr::Fap(n(f), args(ys)))
    }

    fn apply(x: VarId, f: VarId, ys: &[VarId]) -> Instr {
        Instr::Vdecl(x, Object, Expr::Ap(f, args(ys)))
    }

    /// `let x := pap T.h ys`.
    fn closure(x: VarId, ys: &[VarId]) -> Instr {
        Instr::Vdecl(x, Object, Expr::Pap(n("T.h"), args(ys)))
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

    fn body(instrs: Vec<Instr>, x: VarId) -> FnBody {
        let term = Terminal::Ret(Arg::Var(x));
        FnBody { instrs, term }
    }

    fn function(f: &str, params: &[VarId], body: FnBody) -> Decl {
        Decl::Fdecl {
            name: n(f),
            params: params.iter().map(|x| param(*x)).collect(),
            ty: Object,
            body,
            info: DeclInfo::default(),
        }
    }

    /// `T.h` takes three arguments, `T.narrow` a number first and another one, and any other function two.
    fn sigs(f: &Name) -> Option<Rc<Sig>> {
        let mut params: Vec<Param> = (1..3).map(param).collect();
        match f.to_string().as_str() {
            "T.h" => params.push(param(3)),
            "T.narrow" => params[0].ty = UInt8,
            _ => {}
        }
        Some(Rc::new(Sig {
            params,
            untouched: Vec::new(),
            c: false,
            ret: Object,
            held: Vec::new(),
            held_ret: false,
            element: None,
            on_array: None,
            c_fn: None,
            counted: false,
        }))
    }

    /// `T.g`, which is given a closure of `T.h` with two values as its first argument.
    fn copied() -> Copied {
        Copied {
            of: n("T.g"),
            at: 0,
            f: n("T.h"),
            holds: 2,
            name: n("T.copy"),
        }
    }

    /// What the check says of `T.f (x_1 x_2 x_3 x_4)`.
    fn says(old: &FnBody, new: &FnBody) -> Res<()> {
        let f = |b: &FnBody| function("T.f", &[1, 2, 3, 4], b.clone());
        unmade(&f(old), &f(new), &[copied()], &sigs).0
    }

    /// `let x_5 := pap T.h x_1 x_2; use; dec x_4; ret x_6`, and the same with `now` in the place of both.
    fn of(used: Instr, now: Vec<Instr>) -> (FnBody, FnBody) {
        let old = body(vec![closure(5, &[1, 2]), used, release(4)], 6);
        let new = body([now, vec![release(4)]].concat(), 6);
        (old, new)
    }

    /// spec 048 FR25: what may stand in the place of a closure that's used once: a call of its function with what it holds and the arguments, or of the copy of the function that it's given to.
    /// A mistake in any of these is refused.
    #[test]
    fn each_mistake_in_leaving_out_a_closure_is_refused() {
        let applied = || apply(6, 5, &[3]);
        let given = || call(6, "T.g", &[5, 3]);
        let said = |used: Instr, now: Vec<Instr>| {
            let (old, new) = of(used, now);
            says(&old, &new)
        };
        assert_eq!(said(applied(), vec![call(6, "T.h", &[1, 2, 3])]), Ok(()));
        assert_eq!(said(given(), vec![call(6, "T.copy", &[1, 2, 3])]), Ok(()));
        let other = "something else stands for the use of a closure";
        for (used, now) in [
            // other arguments, in another order, of another function, and the result bound to another variable
            (applied(), call(6, "T.h", &[1, 2, 4])),
            (applied(), call(6, "T.h", &[2, 1, 3])),
            (applied(), call(6, "T.k", &[1, 2, 3])),
            (applied(), call(7, "T.h", &[1, 2, 3])),
            (given(), call(6, "T.copy", &[3, 1, 2])),
            (given(), call(6, "T.h", &[1, 2, 3])),
            (given(), call(6, "T.g", &[1, 3])),
        ] {
            assert_eq!(said(used, vec![now.clone()]), Err(other.into()), "{now:?}");
        }
        // an application to more than it lacks or less gives another closure, or what's applied in turn
        for ys in [&[3, 4][..], &[]] {
            let now = call(6, "T.h", &[&[1, 2], ys].concat());
            assert!(said(apply(6, 5, ys), vec![now]).is_err());
        }
        // given to another function than the one that there's a copy of, as another argument, twice, and a closure of another function
        let same = |f: &str, ys: &[VarId], zs: &[VarId]| {
            said(call(6, f, ys), vec![call(6, "T.copy", zs)]).unwrap_err()
        };
        same("T.k", &[5, 3], &[1, 2, 3]);
        same("T.g", &[3, 5], &[3, 1, 2]);
        same("T.g", &[5, 5], &[1, 2, 1, 2]);
        let (mut old, new) = of(given(), vec![call(6, "T.copy", &[1, 2, 3])]);
        old.instrs[0] = Instr::Vdecl(5, Object, Expr::Pap(n("T.k"), args(&[1, 2])));
        assert!(says(&old, &new).is_err());
        // the closure made for nothing, and not used at all
        let (old, mut new) = of(applied(), vec![call(6, "T.h", &[1, 2, 3])]);
        new.instrs.insert(0, closure(5, &[1, 2]));
        assert!(says(&old, &new).is_err());
        let unused = body(vec![closure(5, &[1, 2])], 3);
        let said = says(&unused, &body(vec![], 3));
        assert_eq!(said, Err("x_5 isn't used".into()));
        // a copy that the old program calls by its name
        let calls = body(vec![call(6, "T.copy", &[1, 2])], 6);
        let said = says(&calls, &calls);
        assert_eq!(said, Err("T.copy is called in both".into()));
    }

    /// spec 048 FR25: where the closure is released, what it holds is, from the last on, as the runtime does it.
    #[test]
    fn what_a_closure_holds_goes_where_the_closure_did() {
        let then = || call(6, "T.k", &[3, 4]);
        let old = body(vec![closure(5, &[1, 2]), release(5), then()], 6);
        let said = |now: &[VarId]| {
            let now = now.iter().map(|x| release(*x));
            says(&old, &body(now.chain([then()]).collect(), 6))
        };
        assert_eq!(said(&[2, 1]), Ok(()));
        for wrong in [&[1, 2][..], &[2], &[1], &[], &[2, 1, 1], &[2, 3]] {
            assert!(said(wrong).is_err(), "{wrong:?}");
        }
    }

    /// spec 048 FR25: nothing binds what a closure holds again while it waits, as no instruction that both codes have names the closure, and its function is called only where applying the
    /// closure is calling it.
    #[test]
    fn a_closure_that_waits_is_left_alone() {
        let now = || call(6, "T.h", &[1, 2, 3]);
        let with = |between: Vec<Instr>| {
            let old = [vec![closure(5, &[1, 2])], between.clone()].concat();
            let old = body([old, vec![apply(6, 5, &[3])]].concat(), 6);
            says(&old, &body([between, vec![now()]].concat(), 6))
        };
        let other = |x: VarId| call(x, "T.k", &[3, 4]);
        assert_eq!(with(vec![other(7)]), Ok(()));
        assert_eq!(with(vec![other(1)]), Err("x_1 is bound again".into()));
        assert_eq!(with(vec![other(5)]), Err("x_5 is bound again".into()));
        let named = with(vec![call(7, "T.k", &[5, 3])]).unwrap_err();
        assert_eq!(named, "x_5 is used where it isn't any more");
        // it's entered with a join point that binds what it holds
        let joined = |x: VarId, i: Instr| {
            let b = Instr::Jdecl(1, vec![param(x)], body(vec![i], 6));
            let term = Terminal::Jmp(1, args(&[4]));
            (b, term)
        };
        let said = |x: VarId| {
            let (old, term) = joined(x, apply(6, 5, &[3]));
            let (new, end) = joined(x, now());
            let old = FnBody {
                instrs: vec![closure(5, &[1, 2]), old],
                term,
            };
            let new = FnBody {
                instrs: vec![new],
                term: end,
            };
            says(&old, &new)
        };
        assert_eq!(said(8), Ok(()));
        let again = "what a closure holds is bound again";
        assert_eq!(said(2), Err(again.into()));
        // a function that takes a number isn't called like a closure
        let of = |e: Expr| body(vec![Instr::Vdecl(5, Object, e), apply(6, 5, &[3])], 6);
        let old = of(Expr::Pap(n("T.narrow"), args(&[1])));
        let said = says(&old, &body(vec![call(6, "T.narrow", &[1, 3])], 6));
        assert_eq!(said, Err("T.narrow isn't called like a closure".into()));
        // (what's erased has no variable in the new code)
        let old = body(vec![closure(5, &[1, 0]), apply(6, 5, &[3])], 6);
        let new = body(vec![call(6, "T.h", &[1, 0, 3])], 6);
        assert!(says(&old, &new).is_err());
    }

    /// spec 048 FR25: a copy takes what the closure holds where the function takes the closure, and nothing else is another thing in it.
    #[test]
    fn a_copy_lacks_the_closure_alone() {
        // `T.g (x_1 x_2) := let x_3 := x_1 x_2; ret x_3`, and the copy, where `x_8` and `x_9` are in the place of `x_1`
        let old = function("T.g", &[1, 2], body(vec![apply(3, 1, &[2])], 3));
        let code = || body(vec![call(3, "T.h", &[8, 9, 2])], 3);
        let said = |new: Decl| unmade_copy(&old, &new, &copied(), &[copied()], &sigs).0;
        let copy = |params: &[VarId]| function("T.copy", params, code());
        assert_eq!(said(copy(&[8, 9, 2])), Ok(()));
        let others = "other parameters";
        for wrong in [
            &[2, 8, 9][..],
            &[8, 9],
            &[8, 9, 2, 4],
            &[8, 8, 2],
            &[8, 2, 2],
        ] {
            assert_eq!(said(copy(wrong)), Err(others.into()), "{wrong:?}");
        }
        let mut number = copy(&[8, 9, 2]);
        if let Decl::Fdecl { params, .. } = &mut number {
            params[1].ty = UInt8;
        }
        assert_eq!(said(number), Err(others.into()));
        // (a tagged scalar may be there, too)
        let mut maybe = copy(&[8, 9, 2]);
        if let Decl::Fdecl { params, .. } = &mut maybe {
            params[1].ty = TObject;
        }
        assert_eq!(said(maybe), Ok(()));
        let swapped = body(vec![call(3, "T.h", &[9, 8, 2])], 3);
        assert!(said(function("T.copy", &[8, 9, 2], swapped)).is_err());
    }
}
