//! spec 015 FR23: inlining of small callees of the same module into a function's IR before it is
//! compiled, as clang does within a translation unit of Lean's C backend. A call `let x := f ys`
//! whose callee is a small function of the module being compiled becomes the callee's body, its
//! parameters bound to the arguments and its variables and join points renamed, with each `ret v`
//! a jump to a new join point `k (x)` whose body is the rest of the caller. The IR is explicit about
//! reference counts, so the callee's `inc`/`dec`s keep their meaning: an owned parameter is
//! consumed by the inlined body as by the call, a borrowed one is not.

use crate::code::FxMap;
use std::sync::Arc;

use crate::name::Name;
use crate::types::{Alt, Arg, Decl, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId};

/// The largest callee inlined, in instructions and terminals (nested bodies included): a boxed
/// wrapper, a monad instance's lambda, a projection or a small constructor function.
const MAX_CALLEE: usize = 12;
/// The largest function inlined into itself, once: a tree's walk or builder (BinaryTrees.make'
/// is 13).
const MAX_OWN: usize = 24;
/// The most instructions inlining adds to one function.
const MAX_GROWTH: usize = 400;
/// spec 046 FR15: the largest loop inlined, in instructions and terminals (`Array.contains`'s
/// `anyMUnsafe.any` of characters is 13).
const MAX_LOOP: usize = 32;

/// `decl` with its calls to small functions inlined, if any qualifies. `callee` gives the IR of a
/// function that may be inlined (`None`: never, e.g. another module's or a ported one).
#[cfg(test)]
pub(super) fn inline_calls(
    decl: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Option<Decl> {
    inline_calls_charging(decl, callee).map(|(d, _)| d)
}

/// [`inline_calls`], with the variables of the constructors scalar replacement removed: each is a
/// placeholder (`let p := 0`) where compiled code still charges the allocation's heartbeat.
pub(super) fn inline_calls_charging(
    decl: &Decl,
    callee: &dyn Fn(&Name) -> Option<Arc<Decl>>,
) -> Option<(Decl, crate::code::FxSet<VarId>)> {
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
        me: name,
        next_var: info.max_var + 1,
        next_jp: info.max_jp + 1,
        growth: 0,
        inlined: 0,
    };
    let body = cx.body(body);
    if cx.inlined == 0 {
        return None;
    }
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
    let mut info = info.clone();
    info.max_var = cx.next_var;
    info.max_jp = cx.next_jp;
    Some((
        Decl::Fdecl {
            name: name.clone(),
            params: params.clone(),
            ty: ty.clone(),
            body,
            info,
        },
        removed.into_iter().collect(),
    ))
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
        me: name,
        next_var: info.max_var + 1,
        next_jp: info.max_jp + 1,
        growth: 0,
        inlined: 0,
    };
    let body = cx.loops(body);
    if cx.inlined == 0 {
        return None;
    }
    let mut info = info.clone();
    info.max_var = cx.next_var;
    info.max_jp = cx.next_jp;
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
/// other than `f` is compiled inline (`inline`), and it allocates, counts and frees no object.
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
        Instr::Inc { .. } | Instr::Dec { .. } | Instr::Del(_) => false,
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

struct Cx<'a> {
    callee: &'a dyn Fn(&Name) -> Option<Arc<Decl>>,
    me: &'a Name,
    next_var: u32,
    next_jp: u32,
    growth: usize,
    inlined: usize,
}

impl Cx<'_> {
    /// The callee of `let _ := f args` to inline, if it qualifies: a function (not a constant) of
    /// at most [`MAX_CALLEE`] instructions, fully applied, within the growth budget, that does not
    /// call itself, or the caller itself (of at most [`MAX_OWN`]) where the call is not a `tail`
    /// call. That unrolls one level of the caller's recursion, as clang does with Lean's C code (a
    /// tree's leaves, half its nodes, then take no call): the copy's own calls stay calls, and a
    /// tail call stays the jump compiled code makes of it.
    fn inlinable(&self, f: &Name, args: &[Arg], tail: bool) -> Option<Arc<Decl>> {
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
        if n > (if own { MAX_OWN } else { MAX_CALLEE }) || self.growth + n > MAX_GROWTH {
            return None;
        }
        let mut calls = Vec::new();
        body.callees(&mut calls);
        if !own && calls.iter().any(|c| c == f) {
            return None;
        }
        // An erased argument can stand only where the parameter is used as an argument.
        for (p, a) in params.iter().zip(args) {
            if *a == Arg::Erased && used_as_var(body, p.x) {
                return None;
            }
        }
        Some(d)
    }

    fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for (i, ins) in b.instrs.iter().enumerate() {
            match ins {
                Instr::Vdecl(x, ty, Expr::Fap(f, args)) => {
                    let tail = i + 1 == b.instrs.len()
                        && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x);
                    let Some(d) = self.inlinable(f, args, tail) else {
                        instrs.push(ins.clone());
                        continue;
                    };
                    let Decl::Fdecl { params, body, .. } = &*d else {
                        unreachable!()
                    };
                    self.growth += size(body);
                    self.inlined += 1;
                    // The rest of the caller, itself inlined, as the join point `k (x)`.
                    let rest = self.body(&FnBody {
                        instrs: b.instrs[i + 1..].to_vec(),
                        term: b.term.clone(),
                    });
                    let k = self.fresh_jp();
                    instrs.push(Instr::Jdecl(
                        k,
                        vec![Param {
                            x: *x,
                            borrow: false,
                            ty: ty.clone(),
                        }],
                        rest,
                    ));
                    let mut r = Rename {
                        vars: params.iter().zip(args).map(|(p, a)| (p.x, *a)).collect(),
                        jps: FxMap::default(),
                        ret: k,
                        keep_binders: false,
                        keep_rets: false,
                        back: None,
                        cx: self,
                    };
                    let inlined = r.body(body);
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
    fn loop_inlinable(&self, f: &Name, args: &[Arg]) -> Option<Arc<Decl>> {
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
        if n > MAX_LOOP || self.growth + n > MAX_GROWTH || !is_loop(f, body) {
            return None;
        }
        for (p, a) in params.iter().zip(args) {
            if *a == Arg::Erased && used_as_var(body, p.x) {
                return None;
            }
        }
        Some(d)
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
                    self.growth += size(body);
                    self.inlined += 1;
                    let tail = i + 1 == b.instrs.len()
                        && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x);
                    // The rest of the caller, its loops inlined, as the join point `k (x)`.
                    let k = if tail {
                        0
                    } else {
                        let rest = self.loops(&FnBody {
                            instrs: b.instrs[i + 1..].to_vec(),
                            term: b.term.clone(),
                        });
                        let k = self.fresh_jp();
                        instrs.push(Instr::Jdecl(
                            k,
                            vec![Param {
                                x: *x,
                                borrow: false,
                                ty: ty.clone(),
                            }],
                            rest,
                        ));
                        k
                    };
                    let l = self.fresh_jp();
                    let ps: Vec<Param> = params
                        .iter()
                        .map(|p| Param {
                            x: self.fresh_var(),
                            borrow: p.borrow,
                            ty: p.ty.clone(),
                        })
                        .collect();
                    let mut r = Rename {
                        vars: params
                            .iter()
                            .zip(&ps)
                            .map(|(p, q)| (p.x, Arg::Var(q.x)))
                            .collect(),
                        jps: FxMap::default(),
                        ret: k,
                        keep_binders: false,
                        keep_rets: tail,
                        back: Some((f.clone(), l)),
                        cx: self,
                    };
                    let lb = r.body(body);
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

    fn fresh_var(&mut self) -> VarId {
        let v: VarId = self.next_var;
        self.next_var += 1;
        v
    }

    fn fresh_jp(&mut self) -> JoinPointId {
        let j: JoinPointId = self.next_jp;
        self.next_jp += 1;
        j
    }
}

/// Whether `x` occurs in `b` other than as an argument (a variable position: a projection's
/// object, a `case`'s scrutinee, an `inc`, ...).
fn used_as_var(b: &FnBody, x: VarId) -> bool {
    let e = |e: &Expr| match e {
        Expr::Reset(_, y)
        | Expr::Reuse(y, ..)
        | Expr::Proj(_, y)
        | Expr::UProj(_, y)
        | Expr::SProj(_, _, y)
        | Expr::Ap(y, _)
        | Expr::Box(_, y)
        | Expr::Unbox(y)
        | Expr::IsShared(y) => *y == x,
        _ => false,
    };
    b.instrs.iter().any(|i| match i {
        Instr::Vdecl(_, _, ex) => e(ex),
        Instr::Jdecl(_, _, jb) => used_as_var(jb, x),
        Instr::Set(y, ..)
        | Instr::SetTag(y, _)
        | Instr::Del(y)
        | Instr::Inc { x: y, .. }
        | Instr::Dec { x: y, .. } => *y == x,
        Instr::USet(y, _, z) | Instr::SSet(y, _, _, z, _) => *y == x || *z == x,
    }) || match &b.term {
        Terminal::Case { x: y, alts, .. } => {
            *y == x || alts.iter().any(|a| used_as_var(a.body(), x))
        }
        _ => false,
    }
}

/// A callee's body renamed into the caller: its parameters bound to the arguments, its other
/// variables and its join points fresh, each `ret v` a jump to `ret`.
struct Rename<'a, 'b> {
    vars: FxMap<VarId, Arg>,
    jps: FxMap<JoinPointId, JoinPointId>,
    ret: JoinPointId,
    /// Substitution only: binders, join points and `ret`s kept.
    keep_binders: bool,
    /// `ret`s kept: the body replaces a tail call of the caller's.
    keep_rets: bool,
    /// spec 046 FR15: an inlined loop's function and join point: its self tail calls jump back.
    back: Option<(Name, JoinPointId)>,
    cx: &'a mut Cx<'b>,
}

impl Rename<'_, '_> {
    /// A fresh name for the callee's variable `x`, bound here.
    fn bind(&mut self, x: VarId) -> VarId {
        if self.keep_binders {
            return x;
        }
        let v = self.cx.fresh_var();
        self.vars.insert(x, Arg::Var(v));
        v
    }

    fn arg(&self, a: &Arg) -> Arg {
        match a {
            Arg::Var(x) => self.vars.get(x).copied().unwrap_or(Arg::Var(*x)),
            Arg::Erased => Arg::Erased,
        }
    }

    /// The renamed variable `x` (never an erased argument: [`Cx::inlinable`] checks).
    fn var(&self, x: VarId) -> VarId {
        match self.vars.get(&x) {
            Some(Arg::Var(v)) => *v,
            _ => x,
        }
    }

    fn args(&self, args: &[Arg]) -> Vec<Arg> {
        args.iter().map(|a| self.arg(a)).collect()
    }

    fn expr(&self, e: &Expr) -> Expr {
        match e {
            Expr::Ctor(c, args) => Expr::Ctor(c.clone(), self.args(args)),
            Expr::Reset(n, x) => Expr::Reset(*n, self.var(*x)),
            Expr::Reuse(x, c, u, args) => Expr::Reuse(self.var(*x), c.clone(), *u, self.args(args)),
            Expr::Proj(i, x) => Expr::Proj(*i, self.var(*x)),
            Expr::UProj(i, x) => Expr::UProj(*i, self.var(*x)),
            Expr::SProj(n, o, x) => Expr::SProj(*n, *o, self.var(*x)),
            Expr::Fap(f, args) => Expr::Fap(f.clone(), self.args(args)),
            Expr::Pap(f, args) => Expr::Pap(f.clone(), self.args(args)),
            Expr::Ap(x, args) => Expr::Ap(self.var(*x), self.args(args)),
            Expr::Box(t, x) => Expr::Box(t.clone(), self.var(*x)),
            Expr::Unbox(x) => Expr::Unbox(self.var(*x)),
            Expr::Lit(v, o) => Expr::Lit(v.clone(), *o),
            Expr::IsShared(x) => Expr::IsShared(self.var(*x)),
        }
    }

    fn body(&mut self, b: &FnBody) -> FnBody {
        let mut instrs = Vec::with_capacity(b.instrs.len());
        for (k, i) in b.instrs.iter().enumerate() {
            if let (Some((f, l)), Instr::Vdecl(x, _, Expr::Fap(g, ys))) = (&self.back, i)
                && g == f
                && k + 1 == b.instrs.len()
                && matches!(&b.term, Terminal::Ret(Arg::Var(r)) if r == x)
            {
                let l = *l;
                return FnBody {
                    instrs,
                    term: Terminal::Jmp(l, self.args(ys)),
                };
            }
            instrs.push(match i {
                Instr::Vdecl(x, t, e) => {
                    let e = self.expr(e);
                    Instr::Vdecl(self.bind(*x), t.clone(), e)
                }
                Instr::Jdecl(j, ps, jb) => {
                    let nj = if self.keep_binders {
                        *j
                    } else {
                        self.cx.fresh_jp()
                    };
                    self.jps.insert(*j, nj);
                    let ps: Vec<Param> = ps
                        .iter()
                        .map(|p| Param {
                            x: self.bind(p.x),
                            borrow: p.borrow,
                            ty: p.ty.clone(),
                        })
                        .collect();
                    Instr::Jdecl(nj, ps, self.body(jb))
                }
                Instr::Set(x, n, a) => Instr::Set(self.var(*x), *n, self.arg(a)),
                Instr::SetTag(x, c) => Instr::SetTag(self.var(*x), *c),
                Instr::USet(x, n, y) => Instr::USet(self.var(*x), *n, self.var(*y)),
                Instr::SSet(x, n, o, y, t) => {
                    Instr::SSet(self.var(*x), *n, *o, self.var(*y), t.clone())
                }
                Instr::Inc {
                    x,
                    n,
                    check,
                    persistent,
                } => Instr::Inc {
                    x: self.var(*x),
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                },
                Instr::Dec {
                    x,
                    n,
                    check,
                    persistent,
                } => Instr::Dec {
                    x: self.var(*x),
                    n: *n,
                    check: *check,
                    persistent: *persistent,
                },
                Instr::Del(x) => Instr::Del(self.var(*x)),
            });
        }
        let term = match &b.term {
            Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
                tid: tid.clone(),
                x: self.var(*x),
                x_ty: x_ty.clone(),
                alts: alts
                    .iter()
                    .map(|a| match a {
                        Alt::Ctor(c, ab) => Alt::Ctor(c.clone(), self.body(ab)),
                        Alt::Default(ab) => Alt::Default(self.body(ab)),
                    })
                    .collect(),
            },
            Terminal::Ret(a) if self.keep_rets => Terminal::Ret(self.arg(a)),
            Terminal::Ret(a) => Terminal::Jmp(self.ret, vec![self.arg(a)]),
            Terminal::Jmp(j, args) => {
                Terminal::Jmp(self.jps.get(j).copied().unwrap_or(*j), self.args(args))
            }
            Terminal::Unreachable => Terminal::Unreachable,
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
            Some((ps, jb)) if !args.contains(&Arg::Erased) => {
                let map: FxMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                let jb = thread_jumps(subst(&jb, &map), jumps, moved);
                instrs.extend(jb.instrs);
                jb.term
            }
            Some(m) => {
                // An erased argument: keep the join point where it was jumped to, its
                // body as any other: a join point taken out above may be jumped to from there alone.
                let jb = thread_jumps(m.1, jumps, moved);
                instrs.push(Instr::Jdecl(j, m.0, jb));
                Terminal::Jmp(j, args)
            }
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

/// `b` with the variables of `map` replaced (their uses: binders are unique, so none is bound in
/// `b`).
fn subst(b: &FnBody, map: &FxMap<VarId, Arg>) -> FnBody {
    let mut cx = Cx {
        callee: &|_: &Name| None,
        me: &Name::anonymous(),
        next_var: 0,
        next_jp: 0,
        growth: 0,
        inlined: 0,
    };
    let mut r = Rename {
        vars: map.clone(),
        jps: FxMap::default(),
        ret: 0,
        keep_binders: true,
        keep_rets: true,
        back: None,
        cx: &mut cx,
    };
    r.body(b)
}

/// A use of a constructor's variable `p` that does not make it escape.
fn sr_use_ok(b: &FnBody, p: VarId, fields: &[Arg]) -> bool {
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
            Instr::Jdecl(_, _, jb) => sr_use_ok(jb, p, fields),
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
        Terminal::Case { alts, .. } => alts.iter().all(|a| sr_use_ok(a.body(), p, fields)),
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
    map: &mut FxMap<VarId, Arg>,
) -> FnBody {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for i in b.instrs {
        match i {
            Instr::Vdecl(y, _, Expr::Proj(n, q)) if q == p => {
                map.insert(y, fields[n as usize]);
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
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(j, ps, sr_rewrite(jb, p, cidx, fields, map)))
            }
            i => instrs.push(i),
        }
    }
    let term = match b.term {
        Terminal::Case { x, alts, .. } if x == p => {
            let alt = alts
                .iter()
                .find(|a| matches!(a, Alt::Ctor(c, _) if c.cidx == cidx))
                .or_else(|| alts.iter().find(|a| matches!(a, Alt::Default(_))));
            match alt {
                Some(a) => {
                    let ab = sr_rewrite(a.body().clone(), p, cidx, fields, map);
                    instrs.extend(ab.instrs);
                    ab.term
                }
                None => Terminal::Unreachable,
            }
        }
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid,
            x,
            x_ty,
            alts: alts
                .into_iter()
                .map(|a| match a {
                    Alt::Ctor(c, ab) => Alt::Ctor(c, sr_rewrite(ab, p, cidx, fields, map)),
                    Alt::Default(ab) => Alt::Default(sr_rewrite(ab, p, cidx, fields, map)),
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
            if sr_use_ok(&rest, *p, fields) {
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
                let mut map = FxMap::default();
                let rest = sr_rewrite(rest, *p, c.cidx, fields, &mut map);
                let rest = scalar_replace(subst(&rest, &map), removed);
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
        assert!(info.max_var > *p);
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
                    tid: Name::from_dotted("Bool"),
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
        // A body past the callees' limit, within the own one, is inlined into itself.
        let mut instrs: Vec<Instr> = (4..4 + MAX_CALLEE as u32)
            .map(|x| Instr::Vdecl(x, IrType::Object, Expr::Proj(0, 1)))
            .collect();
        instrs.push(call(2, 1));
        let big = Arc::new(fdecl(
            "M.f",
            vec![obj(1)],
            FnBody {
                instrs,
                term: Terminal::Ret(Arg::Var(4)),
            },
            4 + MAX_CALLEE as u32,
        ));
        let Decl::Fdecl { body: big_body, .. } = &*big else {
            unreachable!()
        };
        assert!(size(big_body) > MAX_CALLEE && size(big_body) <= MAX_OWN);
        let lookup_big = |n: &Name| (n == big.name()).then(|| big.clone());
        assert!(inline_calls(&big, &lookup_big).is_some());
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
                    tid: Name::from_dotted("Prod"),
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
        let Some((Decl::Fdecl { body, .. }, charged)) = inline_calls_charging(&main, &lookup)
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
