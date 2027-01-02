//! spec 015 FR23: inlining of small callees into a function's IR before it is compiled, as clang does within a translation unit of Lean's C backend. A call `let x := f ys`
//! whose callee is a small function of the module being compiled, or one of another module's that the object has ([`crate::conv::of_others`]), becomes the callee's body, its
//! parameters bound to the arguments and its variables and join points renamed, with each `ret v`
//! a jump to a new join point `k (x)` whose body is the rest of the caller. The IR is explicit about
//! reference counts, so the callee's `inc`/`dec`s keep their meaning: an owned parameter is
//! consumed by the inlined body as by the call, a borrowed one is not.
//!
//! The innermost calls come first ([`innermost_first`]): what's put in the place of a call has others' code in it already.

use crate::code::FxMap;
use std::sync::Arc;

use crate::name::Name;
use crate::rename::{Given, Numbers, Rename};
use crate::types::{Alt, Arg, Decl, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};

/// The largest callee inlined, in instructions and terminals (nested bodies included). Of 12 to 200 it's the one with which a JavaScript engine and an
/// authorizer in Lean took the least time; by instructions run, 45 and more are about the same for them, and 30 and less are more (spec 015 FR23).
pub(super) const MAX_CALLEE: usize = 60;
/// The largest callee that a function gets which the checks refuse with the larger ones in it, and one that [`only_calls`] another. Without this the small ones would be calls
/// in the first, too: a larger [`MAX_CALLEE`] has the checks refuse more functions, mostly for too many ways into their blocks.
pub(super) const SMALL_CALLEE: usize = 18;
/// The largest function inlined into itself, once: a tree's walk or builder (BinaryTrees.make'
/// is 13).
const MAX_OWN: usize = 24;
/// The most instructions inlining adds to one function: by callees of more than [`SMALL_CALLEE`], and as many again by all else, so that no larger one keeps a small one out.
const MAX_GROWTH: usize = 400;
/// How many instructions inlining has added to a function: by small callees, its own calls and loops; and by larger callees.
pub(super) type Growth = [usize; 2];
/// How deep others' code goes into a function of a program's: what it calls, what that calls, and so on.
pub(super) const DEPTH: usize = 3;
/// spec 046 FR15: the largest loop inlined, in instructions and terminals (`Array.contains`'s
/// `anyMUnsafe.any` of characters is 13).
const MAX_LOOP: usize = 32;

/// `decl` with its calls to small functions inlined, if any qualifies, and what that exposed made shorter.
#[cfg(test)]
pub(super) fn inline_calls(
    decl: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Option<Decl> {
    with_callees(decl, callee, MAX_CALLEE, &mut [0; 2]).map(|d| shorter(&d).0)
}

/// `decl` with the code of small functions in the place of its calls of them, and nothing else changed, if any qualifies. `callee`
/// gives the IR of a function that may be inlined (`None`: never, e.g. a ported one), and `most` says how large one may be; `growth`, how much was added before. What compares the two
/// ([`crate::opt::judged::Judged::inlined`]) knows this change alone, so [`shorter`] comes after it.
pub(super) fn with_callees(
    decl: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    most: usize,
    growth: &mut Growth,
) -> Option<Decl> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl
    else {
        return None;
    };
    let mut cx = Cx {
        callee,
        most,
        me: name,
        numbers: Numbers::after(params, body),
        growth: *growth,
        inlined: 0,
    };
    let body = cx.body(body);
    *growth = cx.growth;
    if cx.inlined == 0 {
        return None;
    }
    let info = cx.numbers.note(info);
    Some(Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info,
    })
}

/// `decl`, a function with others' code in it, made shorter, with the variables of the constructors that scalar replacement
/// removed: each is a placeholder (`let p := 0`) where compiled code still charges the allocation's heartbeat.
pub(super) fn shorter(decl: &Decl) -> (Decl, crate::code::FxSet<VarId>) {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl.clone()
    else {
        unreachable!()
    };
    // spec 015 FR23: what inlining exposed: a join point now jumped to once runs at its jump, and
    // a constructor that no longer escapes (an `EStateM.Result`, an `Option`, a pair built by the
    // callee and taken apart by the caller) is not allocated.
    let mut removed = Vec::new();
    let body = {
        let mut jumps = FxMap::default();
        count_jumps(&body, &mut jumps);
        scalar_replace(
            thread_jumps(body, &jumps, &mut FxMap::default()),
            &mut removed,
        )
    };
    (
        Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        },
        removed.into_iter().collect(),
    )
}

/// spec 046 FR15: `decl` with its calls of small loops inlined, if any: of a function whose only
/// calls of itself are tail calls (`Array.contains`'s `anyMUnsafe.any`, a `foldl`, a `forIn` over a
/// range), which Lean's C backend emits as a `goto` loop that clang inlines into its callers. The
/// call `let x := f ys` becomes a join point `l (ps)` entered with `jmp l ys`: the callee's body,
/// renamed, each self tail call a jump back to `l` (the loop's back edge, the one jump to a join
/// point from its own body) and each `ret v` a jump to the rest of the caller, `k (x)` (a `ret`
/// where the call is the caller's tail call). `callee` gives the IR of a loop that may be inlined.
pub(super) fn inline_loops(
    decl: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Option<Decl> {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = decl
    else {
        return None;
    };
    let mut cx = Cx {
        callee,
        most: 0,
        me: name,
        numbers: Numbers::after(params, body),
        growth: [0; 2],
        inlined: 0,
    };
    let body = cx.loops(body);
    if cx.inlined == 0 {
        return None;
    }
    let info = cx.numbers.note(info);
    Some(Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body,
        info,
    })
}

/// spec 046 FR15: whether the body `b` of `f` calls `f`, and only in tail position (`let x := f ys;
/// ret x`): a loop.
pub(super) fn is_loop(f: &Name, b: &FnBody) -> bool {
    fn count(b: &FnBody, f: &Name, tail: &mut usize, other: &mut usize) {
        for (k, i) in b.instrs.iter().enumerate() {
            match i {
                Instr::Vdecl(x, _, Expr::Fap(g, _)) if g == f => {
                    if k + 1 == b.instrs.len()
                        && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x)
                    {
                        *tail += 1;
                    } else {
                        *other += 1;
                    }
                }
                Instr::Vdecl(_, _, Expr::Pap(g, _)) if g == f => *other += 1,
                Instr::Jdecl(_, _, jb) => count(jb, f, tail, other),
                _ => {}
            }
        }
        if let Terminal::Case { alts, .. } = &b.term {
            for a in alts {
                count(a.body(), f, tail, other);
            }
        }
    }
    let (mut tail, mut other) = (0, 0);
    count(b, f, &mut tail, &mut other);
    tail > 0 && other == 0
}

/// spec 046 FR15: whether the body `b` of the loop `f` calls nothing: each function it applies
/// other than `f` is compiled inline (`inline`), and it allocates, releases and frees no object.
/// (To count one once more takes no call, so a loop may return an object that it found.)
/// Inlined, such a loop holds no value across a call, so its caller saves no more registers on
/// entry: a loop that calls would have every run of its caller pay for it, even one taking
/// another path (Cranelift saves the callee-saved registers a function uses on entry).
pub(super) fn calls_nothing(f: &Name, b: &FnBody, inline: &dyn Fn(&Name) -> bool) -> bool {
    b.instrs.iter().all(|i| match i {
        Instr::Vdecl(_, _, e) => match e {
            Expr::Fap(g, _) => g == f || inline(g),
            Expr::Proj(..)
            | Expr::UProj(..)
            | Expr::SProj(..)
            | Expr::Lit(..)
            | Expr::Unbox(_)
            | Expr::IsShared(_) => true,
            Expr::Ctor(..)
            | Expr::Reset(..)
            | Expr::Reuse(..)
            | Expr::Pap(..)
            | Expr::Ap(..)
            | Expr::Box(..) => false,
        },
        Instr::Jdecl(_, _, jb) => calls_nothing(f, jb, inline),
        Instr::Set(..) | Instr::SetTag(..) | Instr::USet(..) | Instr::SSet(..) => true,
        Instr::Inc { .. } => true,
        Instr::Dec { .. } | Instr::Del(_) => false,
    }) && match &b.term {
        Terminal::Case { alts, .. } => alts.iter().all(|a| calls_nothing(f, a.body(), inline)),
        _ => true,
    }
}

/// The size of a body in instructions and terminals, nested bodies included.
pub(super) fn size(b: &FnBody) -> usize {
    let nested: usize = b
        .instrs
        .iter()
        .map(|i| match i {
            Instr::Jdecl(_, _, jb) => size(jb),
            _ => 1,
        })
        .sum();
    let term = match &b.term {
        Terminal::Case { alts, .. } => 1 + alts.iter().map(|a| size(a.body())).sum::<usize>(),
        _ => 1,
    };
    nested + term
}

/// Whether the function `d` can be put in the place of another one's call of it: it has at most `most` instructions, and doesn't call itself.
pub(super) fn is_put_in_place(d: &Decl, most: usize) -> bool {
    let Decl::Fdecl { name, body, .. } = d else {
        return false;
    };
    size(body) <= most && !calls_of(d).contains(name)
}

/// How many instructions a function may have whose code takes the place of a call in `d`.
pub(super) fn largest(d: &Decl) -> usize {
    match only_calls(d) {
        true => SMALL_CALLEE,
        false => MAX_CALLEE,
    }
}

/// Whether the function `d` does nothing but call another one: a boxed version, or one that leaves out what's erased. With a large function's code in the place of that call it
/// would be as large, and take hardly less time.
fn only_calls(d: &Decl) -> bool {
    let Decl::Fdecl { body, .. } = d else {
        return false;
    };
    let is_call = |i: &Instr| matches!(i, Instr::Vdecl(_, _, Expr::Fap(..)));
    let mut others = body.instrs.iter().filter(|i| !is_call(i));
    matches!(body.term, Terminal::Ret(_))
        && body.instrs.iter().filter(|i| is_call(i)).count() == 1
        && others.all(|i| {
            matches!(
                i,
                Instr::Vdecl(_, _, Expr::Box(..) | Expr::Unbox(_))
                    | Instr::Inc { .. }
                    | Instr::Dec { .. }
            )
        })
}

/// The functions that `d` calls or makes a closure of.
pub(super) fn calls_of(d: &Decl) -> Vec<Name> {
    let mut calls = Vec::new();
    if let Decl::Fdecl { body, .. } = d {
        body.callees(&mut calls);
    }
    calls
}

/// The places of some functions, that of each one behind those of the functions that it calls, which `calls` has by their places; of some that call each other in a ring, the
/// first one's is the last. And which ring each is in: two have the same one where each comes to the other by calls.
pub(super) fn innermost_first(calls: &[Vec<usize>]) -> (Vec<usize>, Vec<usize>) {
    const NONE: usize = usize::MAX;
    let mut order = Vec::with_capacity(calls.len());
    // When each was seen first, and the earliest of those without a ring so far that it comes to.
    let (mut seen, mut earliest) = (vec![NONE; calls.len()], vec![NONE; calls.len()]);
    let mut ring = vec![NONE; calls.len()];
    let mut without = Vec::new();
    for first in 0..calls.len() {
        let mut next = Some(first).filter(|i| seen[*i] == NONE);
        let mut open = Vec::new();
        loop {
            if let Some(i) = next.take() {
                let now = order.len() + open.len();
                (seen[i], earliest[i]) = (now, now);
                without.push(i);
                open.push((i, calls[i].iter()));
            }
            let Some((i, rest)) = open.last_mut() else {
                break;
            };
            let i = *i;
            match rest.next() {
                Some(&f) if seen[f] == NONE => next = Some(f),
                Some(&f) if ring[f] == NONE => earliest[i] = earliest[i].min(seen[f]),
                Some(_) => {}
                None => {
                    order.push(i);
                    open.pop();
                    if let Some((by, _)) = open.last() {
                        earliest[*by] = earliest[*by].min(earliest[i]);
                    }
                    if earliest[i] == seen[i] {
                        let from = without.iter().rposition(|f| *f == i).expect("it has none");
                        without.drain(from..).for_each(|f| ring[f] = i);
                    }
                }
            }
        }
    }
    (order, ring)
}

struct Cx<'a> {
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    /// The largest callee put in the place of its call, in instructions.
    most: usize,
    me: &'a Name,
    numbers: Numbers,
    growth: Growth,
    inlined: usize,
}

impl Cx<'_> {
    /// The callee of `let _ := f args` to inline, if it qualifies: a function (not a constant) that
    /// [`is_put_in_place`], fully applied, or the caller itself (of at most [`MAX_OWN`]) where the call is not a `tail` call; and within the budget
    /// ([`Cx::may_grow`]). The second unrolls one level of the caller's recursion, as clang does with Lean's C code (a
    /// tree's leaves, half its nodes, then take no call): the copy's own calls stay calls, and a
    /// tail call stays the jump compiled code makes of it.
    fn inlinable(&mut self, f: &Name, args: &[Arg], tail: bool) -> Option<(Arc<Decl>, Given)> {
        let own = f == self.me;
        if (own && tail) || args.is_empty() {
            return None;
        }
        let d = (self.callee)(f)?;
        let Decl::Fdecl { params, body, .. } = &*d else {
            return None;
        };
        if params.len() != args.len() {
            return None;
        }
        let n = size(body);
        let fits = match own {
            true => n <= MAX_OWN,
            false => is_put_in_place(&d, self.most),
        };
        let given = fits.then(|| Given::args(params, args, body)).flatten()?;
        let is_large = !own && n > SMALL_CALLEE;
        self.may_grow(n, is_large).then_some((d, given))
    }

    /// Whether the function may have `n` instructions more, by a callee that `is_large` or by anything else; then they count.
    fn may_grow(&mut self, n: usize, is_large: bool) -> bool {
        let so_far = &mut self.growth[usize::from(is_large)];
        let may = *so_far + n <= MAX_GROWTH;
        *so_far += if may { n } else { 0 };
        may
    }

    fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for (i, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                    let tail = i + 1 == b.instrs.len()
                        && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x);
                    let Some((d, given)) = self.inlinable(f, args, tail) else {
                        instrs.push(ins.clone());
                        continue;
                    };
                    let Decl::Fdecl { body, .. } = &*d else {
                        unreachable!()
                    };
                    self.inlined += 1;
                    // A tail call: what the callee returns the caller does, and the callee's own tail calls stay tail
                    // calls. (Behind a join point they would be none: a loop of two functions, one put into the other,
                    // would use up the stack.)
                    if tail {
                        let inlined = Rename::copy(given, &mut self.numbers).body(body);
                        instrs.extend(inlined.instrs);
                        let term = inlined.term;
                        return FnBody { instrs, term };
                    }
                    // The rest of the caller, itself inlined, as the join point `k (x)`.
                    let rest = self.body(&FnBody {
                        instrs: b.instrs[i + 1..].to_vec(),
                        term: b.term.clone(),
                    });
                    let k = self.numbers.jp();
                    instrs.push(Instr::Jdecl(
                        k,
                        vec![Param {
                            x: *x,
                            borrow: false,
                            ty: ty.clone(),
                        }],
                        rest,
                    ));
                    let inlined = Rename::copy(given, &mut self.numbers).ret_to(k).body(body);
                    instrs.extend(inlined.instrs);
                    return FnBody {
                        instrs,
                        term: inlined.term,
                    };
                }
                Instr::Jdecl(j, ps, jb) => instrs.push(Instr::Jdecl(*j, ps.clone(), self.body(jb))),
                _ => instrs.push(ins.clone()),
            }
        }
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), self.body(ab)),
                        Alt::Default(ab) => Alt::Default(self.body(ab)),
                    })
                    .collect(),
            },
            t => t.clone(),
        };
        FnBody { instrs, term }
    }

    /// spec 046 FR15: the loop of `let _ := f args` to inline, if `f` qualifies: another function
    /// of at most [`MAX_LOOP`] instructions, fully applied, within the growth budget, that calls
    /// itself only in tail position.
    fn loop_inlinable(&mut self, f: &Name, args: &[Arg]) -> Option<Arc<Decl>> {
        if f == self.me || args.is_empty() {
            return None;
        }
        let d = (self.callee)(f)?;
        let Decl::Fdecl { params, body, .. } = &*d else {
            return None;
        };
        if params.len() != args.len() {
            return None;
        }
        let n = size(body);
        if n > MAX_LOOP || !is_loop(f, body) {
            return None;
        }
        Given::args(params, args, body)?;
        self.may_grow(n, false).then_some(d)
    }

    /// spec 046 FR15: `b` with its calls of small loops inlined ([`inline_loops`]).
    fn loops(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for (i, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                    let Some(d) = self.loop_inlinable(f, args) else {
                        instrs.push(ins.clone());
                        continue;
                    };
                    let Decl::Fdecl { params, body, .. } = &*d else {
                        unreachable!()
                    };
                    self.inlined += 1;
                    let tail = i + 1 == b.instrs.len()
                        && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x);
                    // The rest of the caller, its loops inlined, as the join point `k (x)`.
                    let k = if tail {
                        None
                    } else {
                        let rest = self.loops(&FnBody {
                            instrs: b.instrs[i + 1..].to_vec(),
                            term: b.term.clone(),
                        });
                        let k = self.numbers.jp();
                        instrs.push(Instr::Jdecl(
                            k,
                            vec![Param {
                                x: *x,
                                borrow: false,
                                ty: ty.clone(),
                            }],
                            rest,
                        ));
                        Some(k)
                    };
                    let l = self.numbers.jp();
                    let ps: Vec<Param> = params
                        .iter()
                        .map(|p| Param {
                            x: self.numbers.var(),
                            borrow: p.borrow,
                            ty: p.ty.clone(),
                        })
                        .collect();
                    let given = Given::vars(params.iter().zip(&ps).map(|(p, q)| (p.x, q.x)));
                    let mut copy = Rename::copy(given, &mut self.numbers).back_to(f.clone(), l);
                    if let Some(k) = k {
                        copy = copy.ret_to(k);
                    }
                    let lb = copy.body(body);
                    instrs.push(Instr::Jdecl(l, ps, lb));
                    return FnBody {
                        instrs,
                        term: Terminal::Jmp(l, args.clone()),
                    };
                }
                Instr::Jdecl(j, ps, jb) => {
                    instrs.push(Instr::Jdecl(*j, ps.clone(), self.loops(jb)))
                }
                _ => instrs.push(ins.clone()),
            }
        }
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), self.loops(ab)),
                        Alt::Default(ab) => Alt::Default(self.loops(ab)),
                    })
                    .collect(),
            },
            t => t.clone(),
        };
        FnBody { instrs, term }
    }
}

/// How many jumps target each join point of `b`.
fn count_jumps(b: &FnBody, out: &mut FxMap<JoinPointId, usize>) {
    for i in &b.instrs {
        if let Instr::Jdecl(_, _, jb) = i {
            count_jumps(jb, out);
        }
    }
    match &b.term {
        Terminal::Jmp(j, _) => *out.entry(*j).or_default() += 1,
        Terminal::Case { alts, .. } => {
            for a in alts {
                count_jumps(a.body(), out);
            }
        }
        _ => {}
    }
}

/// `b` with each join point jumped to once (with no erased argument) moved to its jump, its
/// parameters replaced by the arguments: variables are unique in a function, and the join point's
/// free variables are still in scope at its jump.
fn thread_jumps(
    b: FnBody,
    jumps: &FxMap<JoinPointId, usize>,
    moved: &mut FxMap<JoinPointId, (Vec<Param>, FnBody)>,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Jdecl(j, ps, jb) if jumps.get(&j) == Some(&1) => {
                moved.insert(j, (ps, jb));
            }
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(j, ps, thread_jumps(jb, jumps, moved)))
            }
            i => instrs.push(i),
        }
    }
    let term = match b.term {
        Terminal::Jmp(j, args) => match moved.remove(&j) {
            Some((ps, jb)) => match variables(&args) {
                Some(vars) => {
                    let mut r = Rename::in_place(ps.iter().map(|p| p.x).zip(vars));
                    let jb = thread_jumps(r.body(&jb), jumps, moved);
                    instrs.extend(jb.instrs);
                    jb.term
                }
                None => {
                    // An erased argument: keep the join point where it was jumped to, its
                    // body as any other: a join point taken out above may be jumped to from there alone.
                    let jb = thread_jumps(jb, jumps, moved);
                    instrs.push(Instr::Jdecl(j, ps, jb));
                    Terminal::Jmp(j, args)
                }
            },
            None => Terminal::Jmp(j, args),
        },
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, thread_jumps(ab, jumps, moved)),
                    Alt::Default(ab) => Alt::Default(thread_jumps(ab, jumps, moved)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

/// `args` as variables, if none of them is erased.
fn variables(args: &[Arg]) -> Option<Vec<VarId>> {
    let var = |a: &Arg| match a {
        Arg::Var(x) => Some(*x),
        Arg::Erased => None,
    };
    args.iter().map(var).collect()
}

/// Whether `b` uses the variable `p` of a constructor (`cidx`, `fields`) without making it escape. (A
/// case that doesn't name it ends with an error where it runs: it stays as it is.)
fn sr_use_ok(b: &FnBody, p: VarId, cidx: u32, fields: &[Arg]) -> bool {
    let arg_is_p = |a: &Arg| *a == Arg::Var(p);
    for i in &b.instrs {
        let ok = match i {
            Instr::Vdecl(_, _, Expr::Proj(n, y)) if *y == p => {
                matches!(fields.get(*n as usize), Some(Arg::Var(_)))
            }
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ctor(_, a) | Expr::Fap(_, a) | Expr::Pap(_, a) => !a.iter().any(arg_is_p),
                Expr::Reuse(y, _, _, a) | Expr::Ap(y, a) => *y != p && !a.iter().any(arg_is_p),
                Expr::Reset(_, y)
                | Expr::Proj(_, y)
                | Expr::UProj(_, y)
                | Expr::SProj(_, _, y)
                | Expr::Box(_, y)
                | Expr::Unbox(y)
                | Expr::IsShared(y) => *y != p,
                Expr::Lit(..) => true,
            },
            Instr::Jdecl(_, _, jb) => sr_use_ok(jb, p, cidx, fields),
            Instr::Dec { x, n, .. } if *x == p => *n == 1,
            Instr::Set(x, _, a) => *x != p && !arg_is_p(a),
            Instr::SetTag(x, _) | Instr::Del(x) | Instr::Inc { x, .. } => *x != p,
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x != p && *y != p,
            Instr::Dec { .. } => true,
        };
        if !ok {
            return false;
        }
    }
    match &b.term {
        Terminal::Case { x, alts, .. } => {
            (*x != p || Alt::of(alts, cidx).is_some())
                && alts.iter().all(|a| sr_use_ok(a.body(), p, cidx, fields))
        }
        Terminal::Ret(a) => !arg_is_p(a),
        Terminal::Jmp(_, a) => !a.iter().any(arg_is_p),
        Terminal::Unreachable => true,
    }
}

/// `b` (the scope of the constructor `p := c fields`, which does not escape it) without `p`: its
/// projections are the fields, a `case` on it is the alternative of its constructor, and a
/// `dec p` releases the fields it owned.
fn sr_rewrite(
    b: FnBody,
    p: VarId,
    cidx: u32,
    fields: &[Arg],
    projected: &mut Vec<(VarId, VarId)>,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Vdecl(y, _, Expr::Proj(n, q)) if q == p => {
                // ([`sr_use_ok`]: no projection is of an erased field)
                if let Arg::Var(v) = fields[n as usize] {
                    projected.push((y, v));
                }
            }
            Instr::Dec { x, .. } if x == p => {
                for f in fields {
                    if let Arg::Var(v) = f {
                        instrs.push(Instr::Dec {
                            x: *v,
                            n: 1,
                            check: true,
                            persistent: false,
                        });
                    }
                }
            }
            Instr::Jdecl(j, ps, jb) => instrs.push(Instr::Jdecl(
                j,
                ps,
                sr_rewrite(jb, p, cidx, fields, projected),
            )),
            i => instrs.push(i),
        }
    }
    let term = match b.term {
        Terminal::Case { x, alts, .. } if x == p => {
            let a = Alt::of(&alts, cidx).expect("sr_use_ok asked for it");
            let ab = sr_rewrite(a.body().clone(), p, cidx, fields, projected);
            instrs.extend(ab.instrs);
            ab.term
        }
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, sr_rewrite(ab, p, cidx, fields, projected)),
                    Alt::Default(ab) => Alt::Default(sr_rewrite(ab, p, cidx, fields, projected)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

/// `b` without the heap constructors (object fields only) that do not escape their scope.
fn scalar_replace(b: FnBody, removed: &mut Vec<VarId>) -> FnBody {
    let mut instrs: Vec<Instr> = Vec::with_capacity(b.instrs.len());
    let mut it = b.instrs.into_iter();
    while let Some(i) = it.next() {
        if let Instr::Vdecl(p, _, Expr::Ctor(c, fields)) = &i
            && c.is_ref()
            && c.usize == 0
            && c.ssize == 0
        {
            let rest = FnBody {
                instrs: it.as_slice().to_vec(),
                term: b.term.clone(),
            };
            if sr_use_ok(&rest, *p, c.cidx, fields) {
                // The allocation Lean would make still counts its heartbeat (one per small
                // object, `lean_alloc_small`): a placeholder the compiler charges it for.
                removed.push(*p);
                instrs.push(Instr::Vdecl(
                    *p,
                    crate::types::IrType::Object,
                    Expr::Lit(
                        crate::types::LitVal::Num(crate::types::Nat::Small(0)),
                        Default::default(),
                    ),
                ));
                let mut projected = Vec::new();
                let rest = sr_rewrite(rest, *p, c.cidx, fields, &mut projected);
                let rest = Rename::in_place(projected).body(&rest);
                let rest = scalar_replace(rest, removed);
                instrs.extend(rest.instrs);
                return FnBody {
                    instrs,
                    term: rest.term,
                };
            }
        }
        instrs.push(match i {
            Instr::Jdecl(j, ps, jb) => Instr::Jdecl(j, ps, scalar_replace(jb, removed)),
            i => i,
        });
    }
    let term = match b.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, scalar_replace(ab, removed)),
                    Alt::Default(ab) => Alt::Default(scalar_replace(ab, removed)),
                })
                .collect(),
        },
        t => t,
    };
    FnBody { instrs, term }
}

#[cfg(test)]
mod order_tests {
    use super::innermost_first;

    /// What [`innermost_first`] says, held against what it is for: each function comes behind those that it calls, but for one in a ring with it; and two are in one ring where each comes to the other by calls, and only there.
    fn holds(calls: &[Vec<usize>]) {
        let n = calls.len();
        let (order, ring) = innermost_first(calls);
        let mut comes_to = vec![vec![false; n]; n];
        for (f, its) in calls.iter().enumerate() {
            its.iter().for_each(|g| comes_to[f][*g] = true);
        }
        for k in 0..n {
            for f in 0..n {
                for g in 0..n {
                    comes_to[f][g] |= comes_to[f][k] && comes_to[k][g];
                }
            }
        }
        let mut at = vec![n; n];
        order.iter().enumerate().for_each(|(k, f)| at[*f] = k);
        assert_eq!(order.len(), n, "{calls:?}");
        for f in 0..n {
            assert!(at[f] < n, "{f} isn't in {order:?} of {calls:?}");
            for g in 0..n {
                let both = f == g || comes_to[f][g] && comes_to[g][f];
                assert_eq!(ring[f] == ring[g], both, "{f} and {g} of {calls:?}");
                if calls[f].contains(&g) && !both {
                    assert!(at[g] < at[f], "{f} before {g} of {calls:?}");
                }
            }
        }
    }

    #[test]
    fn each_function_comes_behind_what_it_calls_and_is_in_its_ring() {
        holds(&[]);
        holds(&[vec![0]]);
        holds(&[vec![1, 2], vec![2], vec![]]);
        // two rings, one of which calls the other, and one that a function of it comes to by way of a third one
        holds(&[
            vec![1],
            vec![0, 2],
            vec![3],
            vec![2, 4],
            vec![5],
            vec![6, 3],
            vec![],
        ]);
        let (order, _) = innermost_first(&[vec![1], vec![2], vec![0]]);
        assert_eq!(order, [2, 1, 0]);
        let mut random = slean_base::random::Random::new(7);
        let mut next = |n: usize| random.below(n as u64) as usize;
        for _ in 0..3_000 {
            let n = 1 + next(9);
            let calls = (0..n).map(|_| (0..next(4)).map(|_| next(n)).collect());
            holds(&calls.collect::<Vec<Vec<usize>>>());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo, IrType};

    fn obj(x: VarId) -> Param {
        Param {
            x,
            borrow: false,
            ty: IrType::Object,
        }
    }

    fn fdecl(name: &str, params: Vec<Param>, body: FnBody, max_var: u32) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty: IrType::Object,
            body,
            info: DeclInfo {
                max_var,
                ..Default::default()
            },
        }
    }

    /// spec 015 FR23: a join point jumped to once with an erased argument stays where it was jumped to, and
    /// what its own body jumps to is still there: `block_1 (a) := ret a; block_2 (y) := jmp block_1 z;
    /// jmp block_2 ◾`, each jumped to once. (`block_1` was taken out to be moved to its jump, in a body never
    /// looked at again: "jump to unknown join point block_1", and the module did not compile.)
    #[test]
    fn a_join_point_kept_for_an_erased_argument_keeps_what_it_jumps_to() {
        let block = |j: JoinPointId, x: VarId, term: Terminal| {
            let body = FnBody {
                instrs: vec![],
                term,
            };
            Instr::Jdecl(j, vec![obj(x)], body)
        };
        let b = FnBody {
            instrs: vec![
                block(1, 2, Terminal::Ret(Arg::Var(2))),
                block(2, 3, Terminal::Jmp(1, vec![Arg::Var(9)])),
            ],
            term: Terminal::Jmp(2, vec![Arg::Erased]),
        };
        let mut jumps = FxMap::default();
        count_jumps(&b, &mut jumps);
        assert_eq!((jumps[&1], jumps[&2]), (1, 1));
        let b = thread_jumps(b, &jumps, &mut FxMap::default());
        // `block_2 (y) := ret z; jmp block_2 ◾`
        let FnBody { instrs, term } = &b;
        assert!(matches!(term, Terminal::Jmp(2, a) if a == &[Arg::Erased]));
        let [Instr::Jdecl(2, _, kept)] = instrs.as_slice() else {
            panic!("{b:?}")
        };
        assert!(kept.instrs.is_empty());
        assert!(matches!(kept.term, Terminal::Ret(Arg::Var(9))), "{kept:?}");
    }

    /// `M.pair a b := ret (Prod.mk a b)`.
    fn pair() -> Decl {
        let ctor = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        fdecl(
            "M.pair",
            vec![obj(1), obj(2)],
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Ctor(ctor, vec![Arg::Var(1), Arg::Var(2)]),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
            3,
        )
    }

    /// `M.main x := let y := M.pair x x; ret y`.
    fn main() -> Decl {
        fdecl(
            "M.main",
            vec![obj(1)],
            FnBody {
                instrs: vec![Instr::Vdecl(
                    2,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("M.pair"), vec![Arg::Var(1), Arg::Var(1)]),
                )],
                term: Terminal::Ret(Arg::Var(2)),
            },
            2,
        )
    }

    /// spec 015 FR23: a small callee's body replaces the call, its parameters bound to the
    /// arguments, its variables fresh, its `ret` a jump to the join point holding the rest of the
    /// caller.
    #[test]
    fn a_small_callee_is_inlined_with_its_ret_a_jump_to_the_rest() {
        let pair = Arc::new(pair());
        let lookup = |f: &Name| (f == pair.name()).then(|| pair.clone());
        let Some(Decl::Fdecl { body, info, .. }) = inline_calls(&main(), &lookup) else {
            panic!("not inlined");
        };
        let mut calls = vec![];
        body.callees(&mut calls);
        assert!(calls.is_empty(), "{calls:?}");
        // The join point `k (y) := ret y`, jumped to once, then runs at its jump: `ret p`.
        let [Instr::Vdecl(p, _, Expr::Ctor(_, args))] = &body.instrs[..] else {
            panic!("{body:?}");
        };
        assert_eq!(
            args,
            &[Arg::Var(1), Arg::Var(1)],
            "parameters bound to the arguments"
        );
        assert!(*p > 2, "the callee's variable is fresh");
        assert_eq!(body.term, Terminal::Ret(Arg::Var(*p)));
        assert!(info.max_var >= *p);
    }

    /// `M.loop a i := let c := M.done i; case c of false → let j := M.next i; let r := M.loop a j;
    /// ret r | true → ret a`, or with `then_` after its own call when `tail` is false.
    fn loop_fn(tail: bool) -> Decl {
        let bool_ctor = |cidx, n: &str| CtorInfo {
            name: Name::from_dotted(n),
            cidx,
            size: 0,
            usize: 0,
            ssize: 0,
        };
        let fap = |f: &str, args: Vec<Arg>| Expr::Fap(Name::from_dotted(f), args);
        let mut again = vec![
            Instr::Vdecl(4, IrType::Object, fap("M.next", vec![Arg::Var(2)])),
            Instr::Vdecl(
                5,
                IrType::Object,
                fap("M.loop", vec![Arg::Var(1), Arg::Var(4)]),
            ),
        ];
        let mut ret = 5;
        if !tail {
            again.push(Instr::Vdecl(
                6,
                IrType::Object,
                fap("M.use", vec![Arg::Var(5)]),
            ));
            ret = 6;
        }
        fdecl(
            "M.loop",
            vec![obj(1), obj(2)],
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::UInt8,
                    fap("M.done", vec![Arg::Var(2)]),
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Bool").into(),
                    x: 3,
                    x_ty: IrType::UInt8,
                    alts: vec![
                        Alt::Ctor(
                            bool_ctor(0, "Bool.false"),
                            FnBody {
                                instrs: again,
                                term: Terminal::Ret(Arg::Var(ret)),
                            },
                        ),
                        Alt::Ctor(
                            bool_ctor(1, "Bool.true"),
                            FnBody {
                                instrs: vec![],
                                term: Terminal::Ret(Arg::Var(1)),
                            },
                        ),
                    ],
                },
            },
            6,
        )
    }

    /// `M.main x := let y := M.loop x x; ret y`, or `...; let z := M.use y; ret z` unless `tail`.
    fn loop_caller(tail: bool) -> Decl {
        let mut instrs = vec![Instr::Vdecl(
            2,
            IrType::Object,
            Expr::Fap(Name::from_dotted("M.loop"), vec![Arg::Var(1), Arg::Var(1)]),
        )];
        let mut ret = 2;
        if !tail {
            instrs.push(Instr::Vdecl(
                3,
                IrType::Object,
                Expr::Fap(Name::from_dotted("M.use"), vec![Arg::Var(2)]),
            ));
            ret = 3;
        }
        fdecl(
            "M.main",
            vec![obj(1)],
            FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(ret)),
            },
            3,
        )
    }

    /// The join points `b` declares, with their parameters and bodies.
    fn jps(b: &FnBody) -> Vec<(JoinPointId, &[Param], &FnBody)> {
        b.instrs
            .iter()
            .filter_map(|i| match i {
                Instr::Jdecl(j, ps, jb) => Some((*j, ps.as_slice(), jb)),
                _ => None,
            })
            .collect()
    }

    /// spec 015 FR23, spec 046 FR10: a callee put in the place of a tail call ends its caller itself, so its own tail call
    /// stays one. Of `M.loop a i := let r := M.pong a i; ret r` and `M.pong`, which ends with a call of `M.loop`, a loop
    /// remains that needs no frame for each turn.
    #[test]
    fn a_tail_call_of_an_inlined_callee_stays_one() {
        let Decl::Fdecl {
            params, body, info, ..
        } = loop_fn(true)
        else {
            unreachable!()
        };
        let pong = Arc::new(fdecl("M.pong", params, body, info.max_var));
        let call = Expr::Fap(pong.name().clone(), vec![Arg::Var(1), Arg::Var(2)]);
        let body = FnBody {
            instrs: vec![Instr::Vdecl(3, IrType::Object, call)],
            term: Terminal::Ret(Arg::Var(3)),
        };
        let caller = fdecl("M.loop", vec![obj(1), obj(2)], body, 3);
        let lookup = |f: &Name| (f == pong.name()).then(|| pong.clone());
        let Some(Decl::Fdecl { body, .. }) = inline_calls(&caller, &lookup) else {
            panic!("not inlined");
        };
        assert!(jps(&body).is_empty(), "{body:?}");
        let Terminal::Case { alts, .. } = &body.term else {
            panic!("{body:?}");
        };
        let again = alts[0].body();
        let Some(Instr::Vdecl(r, _, Expr::Fap(f, _))) = again.instrs.last() else {
            panic!("{again:?}");
        };
        assert_eq!(*f, Name::from_dotted("M.loop"));
        assert_eq!(again.term, Terminal::Ret(Arg::Var(*r)));
        assert_eq!(alts[1].body().term, Terminal::Ret(Arg::Var(1)));
    }

    /// The join points `b` jumps to, nested bodies included.
    fn jumps(b: &FnBody, out: &mut Vec<(JoinPointId, Vec<Arg>)>) {
        for i in &b.instrs {
            if let Instr::Jdecl(_, _, jb) = i {
                jumps(jb, out);
            }
        }
        match &b.term {
            Terminal::Jmp(j, args) => out.push((*j, args.clone())),
            Terminal::Case { alts, .. } => alts.iter().for_each(|a| jumps(a.body(), out)),
            _ => {}
        }
    }

    /// spec 046 FR15: a call of a loop (a function calling itself only in tail position) becomes
    /// a join point holding the callee's body, entered with the call's arguments: its self tail
    /// call jumps back to the join point and its `ret` to the rest of the caller.
    #[test]
    fn a_loop_is_inlined_as_a_join_point_jumping_back_to_itself() {
        let lp = Arc::new(loop_fn(true));
        let lookup = |f: &Name| (f == lp.name()).then(|| lp.clone());
        let Some(Decl::Fdecl { body, info, .. }) = inline_loops(&loop_caller(false), &lookup)
        else {
            panic!("not inlined");
        };
        let mut calls = vec![];
        body.callees(&mut calls);
        assert!(!calls.contains(&Name::from_dotted("M.loop")), "{calls:?}");
        let [(k, kps, rest), (l, lps, lb)] = jps(&body)[..] else {
            panic!("{body:?}");
        };
        assert_eq!(kps.iter().map(|p| p.x).collect::<Vec<_>>(), [2], "k (y)");
        assert_eq!(
            rest.term,
            Terminal::Ret(Arg::Var(3)),
            "the rest of the caller"
        );
        assert_eq!(body.term, Terminal::Jmp(l, vec![Arg::Var(1), Arg::Var(1)]));
        let fresh: Vec<VarId> = lps.iter().map(|p| p.x).collect();
        assert!(fresh.iter().all(|x| *x > 3), "{fresh:?}");
        let mut js = vec![];
        jumps(lb, &mut js);
        let back = js
            .iter()
            .find(|(j, _)| *j == l)
            .expect("a jump back to the loop");
        assert_eq!(
            back.1[0],
            Arg::Var(fresh[0]),
            "the loop's first parameter passed on"
        );
        assert!(
            js.contains(&(k, vec![Arg::Var(fresh[0])])),
            "its ret a jump to the rest: {js:?}"
        );
        assert!(info.max_var >= *fresh.iter().max().unwrap());
    }

    /// spec 046 FR15: where the call is the caller's tail call, the loop's `ret` stays a `ret`;
    /// a function calling itself other than in tail position is no loop, and a function's own
    /// loop stays its own.
    #[test]
    fn a_tail_called_loop_returns_and_non_loops_stay_calls() {
        let lp = Arc::new(loop_fn(true));
        let lookup = |f: &Name| (f == lp.name()).then(|| lp.clone());
        let Some(Decl::Fdecl { body, .. }) = inline_loops(&loop_caller(true), &lookup) else {
            panic!("not inlined");
        };
        let [(l, _, lb)] = jps(&body)[..] else {
            panic!("{body:?}");
        };
        let mut js = vec![];
        jumps(lb, &mut js);
        assert!(
            js.iter().all(|(j, _)| *j == l),
            "only the back edge: {js:?}"
        );
        let Terminal::Case { alts, .. } = &lb.term else {
            panic!("{lb:?}")
        };
        assert!(matches!(alts[1].body().term, Terminal::Ret(_)));
        let rec = Arc::new(loop_fn(false));
        assert!(inline_loops(&loop_caller(false), &|_: &Name| Some(rec.clone())).is_none());
        assert!(inline_loops(&loop_fn(true), &|_: &Name| Some(lp.clone())).is_none());
    }

    /// spec 015 FR23: how large a callee may be, whether it runs from its start to its end or has alternatives.
    #[test]
    fn a_callee_is_inlined_up_to_the_limit() {
        let reads =
            |n: usize| (0..n as u32).map(|k| Instr::Vdecl(k + 3, IrType::Object, Expr::Proj(k, 1)));
        let of = |n: usize, term: Terminal| {
            let body = FnBody {
                instrs: reads(n).collect(),
                term,
            };
            Arc::new(fdecl("M.pair", vec![obj(1), obj(2)], body, 99))
        };
        let inlined = |d: Arc<Decl>| inline_calls(&main(), &|_: &Name| Some(d.clone())).is_some();
        let straight = |size: usize| of(size - 1, Terminal::Ret(Arg::Var(3)));
        // a `case` with one way out: itself, and what its alternative ends with
        let case = |size: usize| {
            let ends = FnBody {
                instrs: vec![],
                term: Terminal::Ret(Arg::Var(3)),
            };
            let term = Terminal::Case {
                tid: Name::from_dotted("T").into(),
                x: 1,
                x_ty: IrType::Object,
                alts: vec![Alt::Default(ends)],
            };
            of(size - 2, term)
        };
        assert!(inlined(straight(MAX_CALLEE)) && inlined(case(MAX_CALLEE)));
        assert!(!inlined(straight(MAX_CALLEE + 1)) && !inlined(case(MAX_CALLEE + 1)));
    }

    /// spec 046 FR15: a loop calls nothing that counts an object once more, as one does that returns what it found; one that
    /// releases or makes an object does.
    #[test]
    fn a_loop_that_counts_calls_nothing() {
        let f = Name::from_dotted("M.loop");
        let with = |i: Instr| FnBody {
            instrs: vec![i],
            term: Terminal::Ret(Arg::Var(1)),
        };
        let calls_nothing = |i: Instr| calls_nothing(&f, &with(i), &|_| false);
        let count = |inc: bool| {
            let (x, n, check, persistent) = (1, 1, true, false);
            match inc {
                true => Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                },
                false => Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                },
            }
        };
        assert!(calls_nothing(count(true)));
        assert!(!calls_nothing(count(false)));
        assert!(!calls_nothing(Instr::Del(1)));
        let boxed = Expr::Box(IrType::UInt64, 1);
        assert!(!calls_nothing(Instr::Vdecl(2, IrType::Object, boxed)));
    }

    /// spec 015 FR23: no inlining of a callee the lookup refuses (another module's, a ported
    /// one) or of a recursive one other than the caller.
    #[test]
    fn refused_and_recursive_callees_stay_calls() {
        assert!(inline_calls(&main(), &|_: &Name| None).is_none());
        let rec = Arc::new(fdecl(
            "M.pair",
            vec![obj(1), obj(2)],
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("M.pair"), vec![Arg::Var(2), Arg::Var(1)]),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
            3,
        ));
        assert!(inline_calls(&main(), &|_: &Name| Some(rec.clone())).is_none());
    }

    /// spec 015 FR23: a function's call of itself that is not a tail call runs its body once
    /// inline, one level of its recursion unrolled: the copy's own calls stay calls, and so does
    /// the tail call, which compiled code makes a jump.
    #[test]
    fn a_functions_own_call_is_inlined_once_unless_a_tail_call() {
        // `M.f x := let y := M.f x; let z := M.f y; ret z`: the first call is not a tail call.
        let call = |x, a| {
            Instr::Vdecl(
                x,
                IrType::Object,
                Expr::Fap(Name::from_dotted("M.f"), vec![Arg::Var(a)]),
            )
        };
        let f = Arc::new(fdecl(
            "M.f",
            vec![obj(1)],
            FnBody {
                instrs: vec![call(2, 1), call(3, 2)],
                term: Terminal::Ret(Arg::Var(3)),
            },
            3,
        ));
        let lookup = |n: &Name| (n == f.name()).then(|| f.clone());
        let Some(Decl::Fdecl { body, .. }) = inline_calls(&f, &lookup) else {
            panic!("its own call is not inlined");
        };
        let mut calls = vec![];
        body.callees(&mut calls);
        // The copy's two calls and the tail call.
        assert_eq!(calls.len(), 3, "{body:?}");
        assert!(
            matches!(&body.term, Terminal::Ret(Arg::Var(_))),
            "the tail call still ends the function: {body:?}"
        );
        // It may have as many instructions as the limit for a function's own call says, which is another than a callee's.
        let of = |n: usize| {
            let reads = (4..).map(|x| Instr::Vdecl(x, IrType::Object, Expr::Proj(0, 1)));
            let mut instrs: Vec<Instr> = reads.take(n - 2).collect();
            instrs.push(call(2, 1));
            let term = Terminal::Ret(Arg::Var(4));
            let d = fdecl("M.f", vec![obj(1)], FnBody { instrs, term }, 99);
            inline_calls(&d, &|_: &Name| Some(Arc::new(d.clone()))).is_some()
        };
        assert!(of(MAX_OWN) && !of(MAX_OWN + 1));
        // A function whose only call of itself is a tail call is left alone.
        let tail_only = fdecl(
            "M.f",
            vec![obj(1)],
            FnBody {
                instrs: vec![call(2, 1)],
                term: Terminal::Ret(Arg::Var(2)),
            },
            2,
        );
        assert!(inline_calls(&tail_only, &lookup).is_none());
    }
}

#[cfg(test)]
mod sr_tests {
    use super::*;
    use crate::types::{CtorInfo, DeclInfo, IrType};

    /// spec 015 FR23: after inlining `M.pair`, the caller's `case` on the pair and projection out
    /// of it read the fields directly and the pair is never allocated; its `dec` releases the
    /// fields.
    #[test]
    fn an_unescaped_constructor_is_not_allocated() {
        let ctor = CtorInfo {
            name: Name::from_dotted("Prod.mk"),
            cidx: 0,
            size: 2,
            usize: 0,
            ssize: 0,
        };
        let o = |x| Param {
            x,
            borrow: false,
            ty: IrType::Object,
        };
        let pair = Arc::new(Decl::Fdecl {
            name: Name::from_dotted("M.pair"),
            params: vec![o(1), o(2)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Ctor(ctor.clone(), vec![Arg::Var(1), Arg::Var(2)]),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
            info: DeclInfo {
                max_var: 3,
                ..Default::default()
            },
        });
        // M.main a b := let p := M.pair a b; case p of Prod.mk => let x := proj[0] p; inc x;
        //   dec p; ret x
        let main = Decl::Fdecl {
            name: Name::from_dotted("M.main"),
            params: vec![o(1), o(2)],
            ty: IrType::Object,
            body: FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::Object,
                    Expr::Fap(Name::from_dotted("M.pair"), vec![Arg::Var(1), Arg::Var(2)]),
                )],
                term: Terminal::Case {
                    tid: Name::from_dotted("Prod").into(),
                    x: 3,
                    x_ty: IrType::Object,
                    alts: vec![Alt::Ctor(
                        ctor,
                        FnBody {
                            instrs: vec![
                                Instr::Vdecl(4, IrType::Object, Expr::Proj(0, 3)),
                                Instr::Inc {
                                    x: 4,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                },
                                Instr::Dec {
                                    x: 3,
                                    n: 1,
                                    check: true,
                                    persistent: false,
                                },
                            ],
                            term: Terminal::Ret(Arg::Var(4)),
                        },
                    )],
                },
            },
            info: DeclInfo {
                max_var: 4,
                ..Default::default()
            },
        };
        let lookup = |f: &Name| (f == pair.name()).then(|| pair.clone());
        let Some((Decl::Fdecl { body, .. }, charged)) =
            with_callees(&main, &lookup, MAX_CALLEE, &mut [0; 2]).map(|d| shorter(&d))
        else {
            panic!("not inlined");
        };
        let dec = |x| Instr::Dec {
            x,
            n: 1,
            check: true,
            persistent: false,
        };
        let inc = Instr::Inc {
            x: 1,
            n: 1,
            check: true,
            persistent: false,
        };
        // The pair's placeholder, where its allocation's heartbeat is still charged.
        let Instr::Vdecl(p, _, Expr::Lit(..)) = &body.instrs[0] else {
            panic!("{body:?}");
        };
        assert_eq!(charged, crate::code::FxSet::from_iter([*p]));
        assert_eq!(body.instrs[1..], [inc, dec(1), dec(2)], "{body:?}");
        assert_eq!(body.term, Terminal::Ret(Arg::Var(1)));
    }
}
