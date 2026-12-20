//! spec 015 FR23: inlining of small callees of the same module into a function's IR before it is
//! compiled, as clang does within a translation unit of Lean's C backend. A call `let x := f ys`
//! whose callee is a small function of the module being compiled becomes the callee's body, its
//! parameters bound to the arguments and its variables and join points renamed, with each `ret v`
//! a jump to a new join point `k (x)` whose body is the rest of the caller. The IR is explicit about
//! reference counts, so the callee's `inc`/`dec`s keep their meaning: an owned parameter is
//! consumed by the inlined body as by the call, a borrowed one is not.

use std::collections::HashMap;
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
) -> Option<(Decl, std::collections::HashSet<VarId>)> {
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
        let mut jumps = HashMap::new();
        count_jumps(&body, &mut jumps);
        scalar_replace(
            thread_jumps(body, &jumps, &mut HashMap::new()),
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
                        jps: HashMap::new(),
                        ret: k,
                        keep_binders: false,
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
    vars: HashMap<VarId, Arg>,
    jps: HashMap<JoinPointId, JoinPointId>,
    ret: JoinPointId,
    /// Substitution only: binders, join points and `ret`s kept.
    keep_binders: bool,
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
        for i in &b.instrs {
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
            Terminal::Ret(a) if self.keep_binders => Terminal::Ret(self.arg(a)),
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
fn count_jumps(b: &FnBody, out: &mut HashMap<JoinPointId, usize>) {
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
    jumps: &HashMap<JoinPointId, usize>,
    moved: &mut HashMap<JoinPointId, (Vec<Param>, FnBody)>,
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
                let map: HashMap<VarId, Arg> = ps.iter().map(|p| p.x).zip(args).collect();
                let jb = thread_jumps(subst(&jb, &map), jumps, moved);
                instrs.extend(jb.instrs);
                jb.term
            }
            Some(m) => {
                // An erased argument: keep the join point where it was jumped to.
                instrs.push(Instr::Jdecl(j, m.0, m.1));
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
fn subst(b: &FnBody, map: &HashMap<VarId, Arg>) -> FnBody {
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
        jps: HashMap::new(),
        ret: 0,
        keep_binders: true,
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
    map: &mut HashMap<VarId, Arg>,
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
                let mut map = HashMap::new();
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
        assert_eq!(charged, std::collections::HashSet::from([*p]));
        assert_eq!(body.instrs[1..], [inc, dec(1), dec(2)], "{body:?}");
        assert_eq!(body.term, Terminal::Ret(Arg::Var(1)));
    }
}
