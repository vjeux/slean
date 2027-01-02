//! spec 015 FR24: which parameters of the functions compiled together leave what they are given untouched, so
//! that a caller may give them an object of its own stack frame (spec 015 FR25): borrowed ones that are only
//! read, or given on to parameters that do the same. What a function reads out of such an object, it may count
//! and keep.
//!
//! What an object made for a frame can reach is looked for in the code. Of each function it reaches, the check
//! proved in Lean then says whether that keeps the promise ([`own::certify`], spec 048 FR9). Both take away
//! until nothing changes, so functions that call one another and only read keep it. Functions of other modules,
//! and C's, promise nothing.

use crate::code::{FxMap, FxSet};
use std::rc::Rc;
use std::sync::Arc;

use super::stack_alloc::fits_frame;
use crate::name::Name;
use crate::opt::own::{self, Sig, Sigs};
use crate::types::{Arg, Decl, Expr, FnBody, Instr, Param, Terminal, VarId};

/// Per function compiled together, per parameter: whether it leaves what it is given untouched.
#[derive(Default)]
pub struct Promises(FxMap<Name, Vec<bool>>);

impl Promises {
    /// What `fns` keep of what an object of a frame could need; `sigs`: what the functions called declare.
    pub(crate) fn of(fns: &[Arc<Decl>], sigs: &Sigs) -> Promises {
        let at: FxMap<&Name, &Arc<Decl>> = fns.iter().map(|d| (d.name(), d)).collect();
        let mut p = reached(fns, &at);
        // (the parameters that take what they are given, or a number, say nothing)
        for (f, ks) in &mut p.0 {
            let borrowed = at[f].params().iter().map(|q| q.borrow && q.ty.is_obj());
            ks.iter_mut().zip(borrowed).for_each(|(k, b)| *k &= b);
        }
        loop {
            let broken: Vec<(Name, usize)> =
                p.all().filter(|(f, k)| touched(at[f], *k, &p)).collect();
            if broken.is_empty() {
                break;
            }
            for (f, k) in broken {
                p.0.get_mut(&f).unwrap()[k] = false;
            }
        }
        loop {
            p.0.retain(|_, ks| ks.contains(&true));
            let told = |f: &Name| {
                let mut s = Sig::clone(&*sigs(f)?);
                s.untouched = p.of_function(f);
                Some(Rc::new(s))
            };
            let none = own::InFrame::default();
            let kept = |f: &Name| own::certify(at[f], &none, &told).is_ok();
            let broken: Vec<Name> = p.0.keys().filter(|f| !kept(f)).cloned().collect();
            if broken.is_empty() {
                return p;
            }
            broken.iter().for_each(|f| drop(p.0.remove(f)));
        }
    }

    /// Of each parameter of `f`, whether it leaves what it is given untouched ([`own::Sig::untouched`]).
    pub(crate) fn of_function(&self, f: &Name) -> Vec<bool> {
        self.0.get(f).cloned().unwrap_or_default()
    }

    pub(crate) fn holds(&self, f: &Name, k: usize) -> bool {
        self.0.get(f).is_some_and(|ks| ks.get(k) == Some(&true))
    }

    fn all(&self) -> impl Iterator<Item = (Name, usize)> {
        self.0.iter().flat_map(|(f, ks)| {
            let kept = ks.iter().enumerate().filter(|(_, k)| **k);
            kept.map(|(k, _)| (f.clone(), k))
        })
    }
}

/// The parameters that an object fit for a frame gets to, through as many calls as it takes. Those that take
/// what they are given are gone through too: once such a function is inlined, the object may stay in the frame.
fn reached(fns: &[Arc<Decl>], at: &FxMap<&Name, &Arc<Decl>>) -> Promises {
    let mut p = Promises::default();
    let mut todo: Vec<(Name, usize)> = Vec::new();
    for (_, body) in fns.iter().filter_map(|d| code(d)) {
        let mut made = FxSet::default();
        for_instrs(body, &mut |i| {
            if let Instr::Vdecl(x, _, Expr::Ctor(c, _)) = i
                && fits_frame(c)
            {
                made.insert(*x);
            }
        });
        given(body, &made, &mut |f, k| todo.push((f.clone(), k)));
    }
    while let Some((f, k)) = todo.pop() {
        let Some((params, body)) = at.get(&f).and_then(|d| code(d)) else {
            continue;
        };
        let ks = p.0.entry(f).or_insert_with(|| vec![false; params.len()]);
        if k < ks.len() && !std::mem::replace(&mut ks[k], true) {
            let x = FxSet::from_iter([params[k].x]);
            given(body, &x, &mut |g, k| todo.push((g.clone(), k)));
        }
    }
    p
}

fn code(d: &Decl) -> Option<(&[Param], &FnBody)> {
    match d {
        Decl::Fdecl { params, body, .. } => Some((params, body)),
        Decl::Extern { .. } => None,
    }
}

/// Calls `f` on each instruction of `b`.
fn for_instrs(b: &FnBody, f: &mut dyn FnMut(&Instr)) {
    for i in &b.instrs {
        f(i);
        if let Instr::Jdecl(_, _, jb) = i {
            for_instrs(jb, f);
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        alts.iter().for_each(|a| for_instrs(a.body(), f));
    }
}

/// Calls `f` on each function that is given one of `xs`, and the parameter.
fn given(b: &FnBody, xs: &FxSet<VarId>, f: &mut dyn FnMut(&Name, usize)) {
    if xs.is_empty() {
        return;
    }
    for_instrs(b, &mut |i| {
        if let Instr::Vdecl(_, _, Expr::Fap(g, ys)) = i {
            for (k, y) in ys.iter().enumerate() {
                if matches!(y, Arg::Var(y) if xs.contains(y)) {
                    f(g, k);
                }
            }
        }
    });
}

/// Whether the function `d` does more with its parameter `k` than read it and give it to parameters that leave
/// it untouched.
fn touched(d: &Decl, k: usize, p: &Promises) -> bool {
    code(d).is_none_or(|(params, body)| touches(body, params[k].x, p))
}

fn touches(b: &FnBody, x: VarId, p: &Promises) -> bool {
    let is_x = |a: &Arg| *a == Arg::Var(x);
    let touch = |i: &Instr| match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Fap(f, ys) => {
                let mut ys = ys.iter().enumerate();
                ys.any(|(j, y)| is_x(y) && !p.holds(f, j))
            }
            Expr::Ctor(_, ys) | Expr::Pap(_, ys) => ys.iter().any(is_x),
            Expr::Reuse(y, _, _, ys) | Expr::Ap(y, ys) => *y == x || ys.iter().any(is_x),
            Expr::Reset(_, y) | Expr::Box(_, y) | Expr::IsShared(y) => *y == x,
            Expr::Proj(..) | Expr::UProj(..) | Expr::SProj(..) | Expr::Unbox(_) | Expr::Lit(..) => {
                false
            }
        },
        Instr::Jdecl(_, _, jb) => touches(jb, x, p),
        Instr::Set(y, _, a) => *y == x || is_x(a),
        Instr::SetTag(y, _)
        | Instr::Del(y)
        | Instr::Inc { x: y, .. }
        | Instr::Dec { x: y, .. }
        | Instr::USet(y, ..)
        | Instr::SSet(y, ..) => *y == x,
    };
    b.instrs.iter().any(touch)
        || match &b.term {
            Terminal::Case { alts, .. } => alts.iter().any(|a| touches(a.body(), x, p)),
            Terminal::Ret(a) => is_x(a),
            Terminal::Jmp(_, ys) => ys.iter().any(is_x),
            Terminal::Unreachable => false,
        }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo, IrType};

    fn named(f: &str) -> Name {
        Name::from_dotted(f)
    }

    fn pair() -> CtorInfo {
        CtorInfo {
            name: named("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        }
    }

    fn f(name: &str, borrow: bool, instrs: Vec<Instr>, term: Terminal) -> Arc<Decl> {
        Arc::new(Decl::Fdecl {
            name: named(name),
            params: vec![Param {
                x: 1,
                borrow,
                ty: IrType::Object,
            }],
            ty: IrType::Object,
            body: FnBody { instrs, term },
            info: DeclInfo::default(),
        })
    }

    fn call(g: &str, x: VarId) -> Expr {
        Expr::Fap(named(g), vec![Arg::Var(x)])
    }

    fn set(x: VarId, e: Expr) -> Instr {
        Instr::Vdecl(x, IrType::Object, e)
    }

    fn inc(x: VarId) -> Instr {
        Instr::Inc {
            x,
            n: 1,
            check: true,
            persistent: false,
        }
    }

    /// Which of `fns`, each given a new pair of a function that calls it, leaves that untouched.
    fn keep(fns: Vec<Arc<Decl>>) -> Vec<String> {
        let one = |x, borrow| Param {
            x,
            borrow,
            ty: IrType::Object,
        };
        let sigs = |g: &Name| {
            let known = g.to_string().starts_with("M.");
            known.then(|| {
                Rc::new(own::Sig {
                    params: vec![one(1, *g != named("M.owned"))],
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
        };
        let made = |d: &Arc<Decl>| {
            let p = Expr::Ctor(pair(), vec![Arg::Var(1), Arg::Erased]);
            let call = set(3, call(&d.name().to_string(), 2));
            f(
                "C.f",
                false,
                vec![set(2, p), call],
                Terminal::Ret(Arg::Var(3)),
            )
        };
        let callers: Vec<Arc<Decl>> = fns.iter().map(made).collect();
        let all: Vec<Arc<Decl>> = fns.iter().cloned().chain(callers).collect();
        let p = Promises::of(&all, &sigs);
        let kept = fns.iter().filter(|d| p.holds(d.name(), 0));
        kept.map(|d| d.name().to_string()).collect()
    }

    /// spec 015 FR24: a borrowed parameter that is only read is left untouched, whatever is done with what is
    /// read out of it; one that is counted, returned, stored, held by a closure, called, asked whether it is
    /// shared or taken is not.
    #[test]
    fn a_parameter_only_read_is_left_untouched() {
        let ret = || Terminal::Ret(Arg::Var(2));
        let stored = Expr::Ctor(pair(), vec![Arg::Var(1), Arg::Erased]);
        let held = Expr::Pap(named("M.read"), vec![Arg::Var(1)]);
        let asked = Instr::Vdecl(3, IrType::UInt8, Expr::IsShared(1));
        let some = || set(2, Expr::Proj(0, 1));
        let fns = vec![
            f("M.read", true, vec![some(), inc(2)], ret()),
            f("M.inc", true, vec![inc(1)], Terminal::Ret(Arg::Var(1))),
            f("M.store", true, vec![inc(1), set(2, stored)], ret()),
            f("M.pap", true, vec![inc(1), set(2, held)], ret()),
            f(
                "M.apply",
                true,
                vec![set(2, Expr::Ap(1, vec![Arg::Erased]))],
                ret(),
            ),
            f("M.shared", true, vec![asked, some(), inc(2)], ret()),
            f("M.owned", false, vec![some(), inc(2)], ret()),
        ];
        assert_eq!(keep(fns), ["M.read"]);
    }

    /// spec 015 FR24: a function that gives its parameter on leaves it untouched if the one it calls does, two
    /// that call one another and only read included; one it doesn't know may do anything.
    #[test]
    fn a_parameter_given_on_is_what_the_callee_does_with_it() {
        let ret = || Terminal::Ret(Arg::Var(2));
        let fns = vec![
            f("M.a", true, vec![set(2, call("M.b", 1))], ret()),
            f("M.b", true, vec![set(2, call("M.a", 1))], ret()),
            f("M.c", true, vec![set(2, call("M.d", 1))], ret()),
            f("M.d", true, vec![inc(1)], Terminal::Ret(Arg::Var(1))),
            f("M.e", true, vec![set(2, call("Other.f", 1))], ret()),
        ];
        assert_eq!(keep(fns), ["M.a", "M.b"]);
    }

    /// spec 015 FR24, spec 048 FR9: a function that the check refuses keeps no promise, nor does one that relies on
    /// it: `M.odd` only reads its parameter, and gives away a field that it only borrows.
    #[test]
    fn what_the_check_refuses_promises_nothing() {
        let ret = || Terminal::Ret(Arg::Var(2));
        let fns = vec![
            f("M.odd", true, vec![set(2, Expr::Proj(0, 1))], ret()),
            f("M.on", true, vec![set(2, call("M.odd", 1))], ret()),
        ];
        assert_eq!(keep(fns), [""; 0]);
    }
}
