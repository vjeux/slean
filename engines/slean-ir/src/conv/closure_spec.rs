//! spec 046 FR7: known closures. A call passing, for one parameter, a closure capturing nothing
//! of a known declaration (`let c := pap h; … g … c …`, or a closed term that is one) calls a copy
//! of the callee specialized on it, when that parameter is only applied, saturated (`ap p ys`),
//! counted (`inc`/`dec`), passed on to a function, or captured by a closure, the functions it
//! reaches so specialized in turn: in the copies each application is a direct call of `h`, the
//! calls and closures passing it on call or close over the other copies (a closure over it then
//! captures nothing), and the closure is gone. `List`'s `DecidableEq` called with
//! `instDecidableEqString` at every comparison of a derived `DecidableEq` (Cedar's records), which
//! closes `instBEqOfDecidableEq` over it for `List.beq`, then compares strings by direct calls, not
//! through `lean_apply_2` and the boxed wrapper.

use crate::code::FxMap;
use std::sync::Arc;

use crate::jit::aot::is_closed_term;
use crate::name::{Comp, Name};
use crate::types::*;

/// The most instructions a callee copied for a known closure has.
const MAX_INSTRS: usize = 200;

/// The most functions copied together for one known closure.
const MAX_COPIES: usize = 16;

/// The unit's functions whose calls now call specialized copies, and the copies.
#[derive(Default)]
pub struct Plan {
    /// Functions of the unit rewritten to call copies, by name.
    pub rewritten: FxMap<Name, Decl>,
    /// The copies, local to the unit.
    pub copies: Vec<Decl>,
}

/// Which copy each name is, for all copies of a unit. A file may declare a function by any name, a copy's
/// among them, and another copy may have it: the calls of the one would call the other.
pub struct CopyNames<'a> {
    /// Whether the environment declares the name.
    declared: &'a dyn Fn(&Name) -> bool,
    of: FxMap<Name, (Name, usize, Name)>,
}

impl<'a> CopyNames<'a> {
    pub fn new(declared: &'a dyn Fn(&Name) -> bool) -> Self {
        let of = FxMap::default();
        CopyNames { declared, of }
    }

    /// The name of the copy of `g` on its parameter `i` for `h`, unless something else has it.
    fn take(&mut self, g: &Name, i: usize, h: &Name) -> Option<Name> {
        let name = copy_name(g, i, h);
        let what = (g.clone(), i, h.clone());
        match self.of.get(&name) {
            Some(of) => *of == what,
            None if (self.declared)(&name) => false,
            None => {
                self.of.insert(name.clone(), what);
                true
            }
        }
        .then_some(name)
    }
}

/// The plan for the unit's functions `funcs`, reading callees with `decl` (the unit's and other
/// modules' declarations), the copies' names `names`'.
pub fn plan(
    funcs: &[Arc<Decl>],
    decl: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    names: &mut CopyNames,
) -> Plan {
    let local: crate::code::FxSet<Name> = funcs.iter().map(|d| d.name().clone()).collect();
    let mut plan = Plan::default();
    let mut made: FxMap<(Name, usize, Name), Option<(Name, bool)>> = FxMap::default();
    for d in funcs {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = &**d
        else {
            continue;
        };
        let mut changed = false;
        let constant = |k: &Name| decl(k).and_then(|d| constant_closure(&d));
        let mut fresh = params
            .iter()
            .map(|q| q.x)
            .chain([max_var(body), info.max_var])
            .max()
            .unwrap_or(0)
            + 1;
        let mut apply = |h: &Name, ys: &[Arg], x: VarId, t: &IrType| -> Option<Vec<Instr>> {
            let hd = decl(h)?;
            if hd.params().len() != ys.len() {
                return None;
            }
            match inlinable(&hd, decl) {
                Some((ps, hb)) => inline_into(&ps, &hb, ys, x, &mut fresh),
                None => Some(vec![Instr::Vdecl(
                    x,
                    t.clone(),
                    Expr::Fap(h.clone(), ys.to_vec()),
                )]),
            }
        };
        let new_body = rewrite_calls(
            body,
            &FxMap::default(),
            &constant,
            &mut apply,
            &mut |g: &Name, i: usize, h: &Name| -> Option<(Name, bool)> {
                let key = (g.clone(), i, h.clone());
                if let Some(n) = made.get(&key) {
                    return n.clone();
                }
                let copy = copy_for(g, i, h, decl, &local, names);
                let n = copy
                    .as_ref()
                    .map(|(cs, owned)| (cs[0].name().clone(), *owned));
                if let Some((cs, _)) = copy {
                    for c in cs {
                        if !plan.copies.iter().any(|d| d.name() == c.name()) {
                            plan.copies.push(c);
                        }
                    }
                }
                made.insert(key, n.clone());
                n
            },
            &mut changed,
        );
        if changed {
            let mut info = info.clone();
            info.max_var = info.max_var.max(fresh - 1);
            plan.rewritten.insert(
                name.clone(),
                Decl::Fdecl {
                    name: name.clone(),
                    params: params.clone(),
                    ty: ty.clone(),
                    body: new_body,
                    info,
                },
            );
        }
    }
    plan
}

/// `body` with each call passing a known closure (`known`: the variables bound to closures
/// capturing nothing in scope, with their functions) calling the copy `copy` makes for it (the
/// callee, the parameter's index and the closure's function; with whether that parameter was
/// owned, the closure then released after the call, as the callee would have).
fn rewrite_calls(
    body: &FnBody,
    known: &FxMap<VarId, Name>,
    constant: &dyn Fn(&Name) -> Option<Name>,
    apply: &mut dyn FnMut(&Name, &[Arg], VarId, &IrType) -> Option<Vec<Instr>>,
    copy: &mut dyn FnMut(&Name, usize, &Name) -> Option<(Name, bool)>,
    changed: &mut bool,
) -> FnBody {
    let mut known = known.clone();
    let mut instrs = Vec::with_capacity(body.instrs.len());
    for i in &body.instrs {
        match i {
            Instr::Vdecl(x, _, Expr::Pap(h, ys)) if ys.is_empty() => {
                known.insert(*x, h.clone());
                instrs.push(i.clone());
            }
            Instr::Vdecl(x, _, Expr::Fap(k, ys))
                if ys.is_empty()
                    && let Some(h) = constant(k) =>
            {
                known.insert(*x, h);
                instrs.push(i.clone());
            }
            // An application of a known closure: a direct call of its function (its wrapper
            // inlined), the closure, which the application consumed, released.
            Instr::Vdecl(x, t, Expr::Ap(c, ys))
                if let Some(h) = known.get(c)
                    && let Some(direct) = apply(h, ys, *x, t) =>
            {
                *changed = true;
                instrs.extend(direct);
                instrs.push(Instr::Dec {
                    x: *c,
                    n: 1,
                    check: true,
                    persistent: false,
                });
            }
            Instr::Vdecl(x, t, Expr::Fap(g, args)) => {
                let site = args.iter().enumerate().find_map(|(k, a)| match a {
                    Arg::Var(v) => known.get(v).map(|h| (k, *v, h.clone())),
                    Arg::Erased => None,
                });
                match site.and_then(|(k, c, h)| copy(g, k, &h).map(|n| (k, c, n))) {
                    Some((k, c, (copy_name, owned))) => {
                        let mut args = args.clone();
                        args.remove(k);
                        *changed = true;
                        instrs.push(Instr::Vdecl(*x, t.clone(), Expr::Fap(copy_name, args)));
                        if owned {
                            instrs.push(Instr::Dec {
                                x: c,
                                n: 1,
                                check: true,
                                persistent: false,
                            });
                        }
                    }
                    None => instrs.push(i.clone()),
                }
            }
            Instr::Jdecl(j, ps, b) => {
                instrs.push(Instr::Jdecl(
                    *j,
                    ps.clone(),
                    rewrite_calls(b, &known, constant, apply, copy, changed),
                ));
            }
            other => instrs.push(other.clone()),
        }
    }
    let term = match &body.term {
        Terminal::Case { tid, x, x_ty, alts } => Terminal::Case {
            tid: tid.clone(),
            x: *x,
            x_ty: x_ty.clone(),
            alts: alts
                .iter()
                .map(|a| match a {
                    Alt::Ctor(c, b) => Alt::Ctor(
                        c.clone(),
                        rewrite_calls(b, &known, constant, apply, copy, changed),
                    ),
                    Alt::Default(b) => {
                        Alt::Default(rewrite_calls(b, &known, constant, apply, copy, changed))
                    }
                })
                .collect(),
        },
        other => other.clone(),
    };
    FnBody { instrs, term }
}

/// The function of the closure capturing nothing that a constant's declaration `d` (a closed term,
/// `let x := pap h; ret x`) is, if it is one.
fn constant_closure(d: &Decl) -> Option<Name> {
    let Decl::Fdecl { params, body, .. } = d else {
        return None;
    };
    match (params.is_empty(), body.instrs.as_slice(), &body.term) {
        (true, [Instr::Vdecl(x, _, Expr::Pap(h, ys))], Terminal::Ret(Arg::Var(r)))
            if ys.is_empty() && x == r =>
        {
            Some(h.clone())
        }
        _ => None,
    }
}

/// The name of the copy of `g` specialized on its parameter `i` being a closure of `h`: `g`, a
/// `_slean_spec_<i>` component, then `h`'s components ([`CopyNames`] keeps two from being one). The copy is
/// called as `g` is, so its name ends in `_boxed` exactly when `g`'s does: that says how a function takes more
/// than 16 parameters ([`crate::jit::takes_array`]).
fn copy_name(g: &Name, i: usize, h: &Name) -> Name {
    let boxed = |n: &Name| n.last_str() == Some("_boxed");
    let of = if boxed(g) { g.prefix() } else { g.clone() };
    let of = of.str(&format!("_slean_spec_{i}"));
    let copy = h.comps().iter().fold(of, |n, c| match c {
        Comp::Str(s) => n.str(s),
        Comp::Num(k) => n.num(*k),
    });
    match (boxed(g), boxed(h)) {
        (true, _) => copy.str("_boxed"),
        (false, true) => copy.str("_copy"),
        (false, false) => copy,
    }
}

/// The copies specializing `g` on its parameter `i` being a closure of `h` capturing nothing: `g`'s
/// and those of the functions its body passes the closure on to (at their own parameter, in turn
/// specialized), if every one's body allows it ([`uses_ok`]) and is small enough; the copy of `g`
/// first, with whether its parameter was owned.
fn copy_for(
    g: &Name,
    i: usize,
    h: &Name,
    decl: &dyn Fn(&Name) -> Option<Arc<Decl>>,
    local: &crate::code::FxSet<Name>,
    names: &mut CopyNames,
) -> Option<(Vec<Decl>, bool)> {
    let hd = decl(h)?;
    let arity = hd.params().len();
    let inline = inlinable(&hd, decl);
    let mut todo = vec![(g.clone(), i)];
    let mut seen: Vec<(Name, usize)> = Vec::new();
    let mut found: Vec<(Arc<Decl>, usize)> = Vec::new();
    while let Some((f, k)) = todo.pop() {
        if seen.contains(&(f.clone(), k)) {
            continue;
        }
        if seen.len() == MAX_COPIES {
            return None;
        }
        seen.push((f.clone(), k));
        let d = decl(&f)?;
        let Decl::Fdecl { params, body, .. } = &*d else {
            return None;
        };
        let p = params.get(k)?.x;
        let mut passes = Vec::new();
        if count(body) > MAX_INSTRS || !uses_ok(body, p, arity, &mut passes) {
            return None;
        }
        // A body copied from another module names only what this unit can link: no closed term
        // of its module (local to that module's object), nothing unknown.
        let mut callees = Vec::new();
        body.callees(&mut callees);
        if callees
            .iter()
            .any(|c| decl(c).is_none() || !local.contains(&f) && is_closed_term(c))
        {
            return None;
        }
        todo.extend(passes);
        found.push((d.clone(), k));
    }
    let owned = match &*found[0].0 {
        Decl::Fdecl { params, .. } => !params[i].borrow,
        Decl::Extern { .. } => return None,
    };
    let set: Vec<(Name, usize)> = found.iter().map(|(d, k)| (d.name().clone(), *k)).collect();
    let mut copies = Vec::new();
    for (d, k) in &found {
        let Decl::Fdecl {
            name,
            params,
            ty,
            body,
            info,
        } = &**d
        else {
            return None;
        };
        let p = params[*k].x;
        let mut fresh = params
            .iter()
            .map(|q| q.x)
            .chain([max_var(body), info.max_var])
            .max()?
            + 1;
        let body = specialize(body, p, h, &set, inline.as_ref(), &mut fresh)?;
        let mut ps = params.clone();
        ps.remove(*k);
        // The inlined bodies' variables are the copy's too: later passes name theirs after them.
        let mut info = info.clone();
        info.max_var = info.max_var.max(fresh - 1);
        copies.push(Decl::Fdecl {
            name: names.take(name, *k, h)?,
            params: ps,
            ty: ty.clone(),
            body,
            info,
        });
    }
    Some((copies, owned))
}

fn count(b: &FnBody) -> usize {
    b.instrs
        .iter()
        .map(|i| match i {
            Instr::Jdecl(_, _, jb) => 1 + count(jb),
            _ => 1,
        })
        .sum::<usize>()
        + match &b.term {
            Terminal::Case { alts, .. } => alts.iter().map(|a| count(a.body())).sum(),
            _ => 1,
        }
}

/// Whether parameter `p` is only applied with `arity` arguments, counted, or passed on once as
/// another function's argument or captured once by a closure (recorded in `passes`: the function
/// and the argument's index).
fn uses_ok(b: &FnBody, p: VarId, arity: usize, passes: &mut Vec<(Name, usize)>) -> bool {
    let is_p = |a: &Arg| matches!(a, Arg::Var(v) if *v == p);
    for ins in &b.instrs {
        let ok = match ins {
            Instr::Vdecl(_, _, e) => match e {
                Expr::Ap(f, ys) => (*f != p || ys.len() == arity) && !ys.iter().any(is_p),
                Expr::Fap(f, ys) => {
                    let at: Vec<usize> = (0..ys.len()).filter(|k| is_p(&ys[*k])).collect();
                    match at.as_slice() {
                        [] => true,
                        [k] => {
                            passes.push((f.clone(), *k));
                            true
                        }
                        _ => false,
                    }
                }
                // a closure capturing it: in the copy, a closure of the callee's own copy
                Expr::Pap(f, ys) => {
                    let at: Vec<usize> = (0..ys.len()).filter(|k| is_p(&ys[*k])).collect();
                    match at.as_slice() {
                        [] => true,
                        [k] => {
                            passes.push((f.clone(), *k));
                            true
                        }
                        _ => false,
                    }
                }
                Expr::Ctor(_, ys) => !ys.iter().any(is_p),
                Expr::Reuse(x, _, _, ys) => *x != p && !ys.iter().any(is_p),
                Expr::Reset(_, x)
                | Expr::Proj(_, x)
                | Expr::UProj(_, x)
                | Expr::SProj(_, _, x)
                | Expr::Box(_, x)
                | Expr::Unbox(x)
                | Expr::IsShared(x) => *x != p,
                Expr::Lit(..) => true,
            },
            Instr::Jdecl(_, _, jb) => uses_ok(jb, p, arity, passes),
            Instr::Set(x, _, a) => *x != p && !is_p(a),
            Instr::SetTag(x, _) | Instr::Del(x) => *x != p,
            Instr::USet(x, _, y) | Instr::SSet(x, _, _, y, _) => *x != p && *y != p,
            Instr::Inc { .. } | Instr::Dec { .. } => true,
        };
        if !ok {
            return false;
        }
    }
    match &b.term {
        Terminal::Ret(a) => !is_p(a),
        Terminal::Jmp(_, ys) => !ys.iter().any(is_p),
        Terminal::Case { x, alts, .. } => {
            *x != p && alts.iter().all(|a| uses_ok(a.body(), p, arity, passes))
        }
        Terminal::Unreachable => true,
    }
}

/// `b` in a copy on its parameter `p` being a closure of `h`: its applications direct calls of
/// `h`, its counting gone, and its calls passing it on calls of the copies of `set` (the functions
/// specialized together, with the closure's index in each).
fn specialize(
    b: &FnBody,
    p: VarId,
    h: &Name,
    set: &[(Name, usize)],
    inline: Option<&(Vec<Param>, FnBody)>,
    fresh: &mut VarId,
) -> Option<FnBody> {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for ins in &b.instrs {
        match ins {
            Instr::Inc { x, .. } | Instr::Dec { x, .. } if *x == p => {}
            Instr::Vdecl(x, t, Expr::Ap(f, ys)) if *f == p => match inline {
                Some((ps, hb)) => instrs.extend(inline_into(ps, hb, ys, *x, fresh)?),
                None => instrs.push(Instr::Vdecl(
                    *x,
                    t.clone(),
                    Expr::Fap(h.clone(), ys.clone()),
                )),
            },
            Instr::Vdecl(x, t, Expr::Fap(f, ys))
                if ys.iter().any(|a| matches!(a, Arg::Var(v) if *v == p)) =>
            {
                let k = ys
                    .iter()
                    .position(|a| matches!(a, Arg::Var(v) if *v == p))?;
                if !set.contains(&(f.clone(), k)) {
                    return None;
                }
                let mut ys = ys.clone();
                ys.remove(k);
                instrs.push(Instr::Vdecl(
                    *x,
                    t.clone(),
                    Expr::Fap(copy_name(f, k, h), ys),
                ));
            }
            Instr::Vdecl(x, t, Expr::Pap(f, ys))
                if ys.iter().any(|a| matches!(a, Arg::Var(v) if *v == p)) =>
            {
                let k = ys
                    .iter()
                    .position(|a| matches!(a, Arg::Var(v) if *v == p))?;
                if !set.contains(&(f.clone(), k)) {
                    return None;
                }
                let mut ys = ys.clone();
                ys.remove(k);
                instrs.push(Instr::Vdecl(
                    *x,
                    t.clone(),
                    Expr::Pap(copy_name(f, k, h), ys),
                ));
            }
            Instr::Jdecl(j, ps, jb) => {
                instrs.push(Instr::Jdecl(
                    *j,
                    ps.clone(),
                    specialize(jb, p, h, set, inline, fresh)?,
                ));
            }
            other => instrs.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let mut new_alts = Vec::with_capacity(alts.len());
            for a in alts {
                new_alts.push(match a {
                    Alt::Ctor(c, jb) => {
                        Alt::Ctor(c.clone(), specialize(jb, p, h, set, inline, fresh)?)
                    }
                    Alt::Default(jb) => Alt::Default(specialize(jb, p, h, set, inline, fresh)?),
                });
            }
            Terminal::Case {
                tid: tid.clone(),
                x: *x,
                x_ty: x_ty.clone(),
                alts: new_alts,
            }
        }
        other => other.clone(),
    };
    Some(FnBody { instrs, term })
}

/// A closure's function whose body is a few straight-line instructions (Lean's `_boxed` wrapper:
/// unbox, call, release, box) naming only what this unit can link, inlined at each application:
/// its parameters and body.
fn inlinable(hd: &Decl, decl: &dyn Fn(&Name) -> Option<Arc<Decl>>) -> Option<(Vec<Param>, FnBody)> {
    straight_line(hd).filter(|(_, b)| {
        let mut callees = Vec::new();
        b.callees(&mut callees);
        callees
            .iter()
            .all(|c| decl(c).is_some() && !is_closed_term(c))
    })
}

/// The parameters and body of `d` when its body is at most eight straight-line instructions
/// (bindings, counting) returning a variable it binds: a closure's function inlinable where the
/// closure is applied.
fn straight_line(d: &Decl) -> Option<(Vec<Param>, FnBody)> {
    let Decl::Fdecl { params, body, .. } = d else {
        return None;
    };
    let Terminal::Ret(Arg::Var(r)) = &body.term else {
        return None;
    };
    let ok = body.instrs.len() <= 8
        && params.iter().all(|q| !q.borrow)
        && body
            .instrs
            .iter()
            .all(|i| matches!(i, Instr::Vdecl(..) | Instr::Inc { .. } | Instr::Dec { .. }))
        && body
            .instrs
            .iter()
            .any(|i| matches!(i, Instr::Vdecl(v, _, _) if v == r));
    ok.then(|| (params.clone(), body.clone()))
}

/// The largest variable a body binds (or 0).
fn max_var(b: &FnBody) -> VarId {
    let mut m = 0;
    for i in &b.instrs {
        match i {
            Instr::Vdecl(x, _, _) => m = m.max(*x),
            Instr::Jdecl(_, ps, jb) => {
                m = m.max(max_var(jb));
                for q in ps {
                    m = m.max(q.x);
                }
            }
            _ => {}
        }
    }
    if let Terminal::Case { alts, .. } = &b.term {
        for a in alts {
            m = m.max(max_var(a.body()));
        }
    }
    m
}

/// The instructions of straight-line body `b` (with parameters `ps`, [`straight_line`]) applied to
/// `args`, binding its result to `result` and its other variables to fresh ones from `fresh`.
fn inline_into(
    ps: &[Param],
    b: &FnBody,
    args: &[Arg],
    result: VarId,
    fresh: &mut VarId,
) -> Option<Vec<Instr>> {
    let Terminal::Ret(Arg::Var(r)) = &b.term else {
        return None;
    };
    if ps.len() != args.len() {
        return None;
    }
    let mut map: FxMap<VarId, Arg> = ps.iter().map(|q| q.x).zip(args.iter().cloned()).collect();
    let mut out = Vec::with_capacity(b.instrs.len());
    for i in &b.instrs {
        match i {
            Instr::Vdecl(v, t, e) => {
                let e = subst(e, &map)?;
                let w = if v == r {
                    result
                } else {
                    *fresh += 1;
                    *fresh - 1
                };
                map.insert(*v, Arg::Var(w));
                out.push(Instr::Vdecl(w, t.clone(), e));
            }
            Instr::Inc {
                x,
                n,
                check,
                persistent,
            } => out.push(Instr::Inc {
                x: var_of(&map, *x)?,
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            Instr::Dec {
                x,
                n,
                check,
                persistent,
            } => out.push(Instr::Dec {
                x: var_of(&map, *x)?,
                n: *n,
                check: *check,
                persistent: *persistent,
            }),
            _ => return None,
        }
    }
    Some(out)
}

/// The variable `v` stands for under `map`, if a variable.
fn var_of(map: &FxMap<VarId, Arg>, v: VarId) -> Option<VarId> {
    match map.get(&v)? {
        Arg::Var(w) => Some(*w),
        Arg::Erased => None,
    }
}

/// `e` with its variables replaced as `map` says (every one must be in it).
fn subst(e: &Expr, map: &FxMap<VarId, Arg>) -> Option<Expr> {
    let args = |ys: &[Arg]| -> Option<Vec<Arg>> {
        ys.iter()
            .map(|a| match a {
                Arg::Var(v) => map.get(v).cloned(),
                Arg::Erased => Some(Arg::Erased),
            })
            .collect()
    };
    let v = |x: VarId| var_of(map, x);
    Some(match e {
        Expr::Ctor(c, ys) => Expr::Ctor(c.clone(), args(ys)?),
        Expr::Reset(n, x) => Expr::Reset(*n, v(*x)?),
        Expr::Reuse(x, c, u, ys) => Expr::Reuse(v(*x)?, c.clone(), *u, args(ys)?),
        Expr::Proj(i, x) => Expr::Proj(*i, v(*x)?),
        Expr::UProj(i, x) => Expr::UProj(*i, v(*x)?),
        Expr::SProj(n, o, x) => Expr::SProj(*n, *o, v(*x)?),
        Expr::Fap(f, ys) => Expr::Fap(f.clone(), args(ys)?),
        Expr::Pap(f, ys) => Expr::Pap(f.clone(), args(ys)?),
        Expr::Ap(x, ys) => Expr::Ap(v(*x)?, args(ys)?),
        Expr::Box(t, x) => Expr::Box(t.clone(), v(*x)?),
        Expr::Unbox(x) => Expr::Unbox(v(*x)?),
        Expr::Lit(l, o) => Expr::Lit(l.clone(), *o),
        Expr::IsShared(x) => Expr::IsShared(v(*x)?),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// spec 046 FR7: a copy of a function is a boxed wrapper exactly when the function is one, whatever the
    /// closure's is.
    #[test]
    fn a_copy_is_named_as_a_wrapper_when_what_it_copies_is_one() {
        let n = Name::from_dotted;
        let all = [
            ("f", 0, "h"),
            ("f", 0, "h._boxed"),
            ("f._boxed", 0, "h"),
            ("f._boxed", 0, "h._boxed"),
        ];
        let more = [
            ("f", 1, "h"),
            ("f", 0, "h.x"),
            ("f.h", 0, "x"),
            ("f", 0, "h_x"),
        ];
        let mut names = std::collections::HashSet::new();
        for (g, i, h) in all.into_iter().chain(more) {
            let copy = copy_name(&n(g), i, &n(h));
            assert_eq!(
                copy.last_str() == Some("_boxed"),
                g.ends_with("_boxed"),
                "{copy}"
            );
            assert!(names.insert(copy.mangle("l_")), "{copy}");
        }
    }

    /// spec 046 FR7: no copy has a name that the file gives a function of its own, or that another copy has.
    #[test]
    fn a_copy_takes_no_name_that_something_else_has() {
        let n = Name::from_dotted;
        let own = n("f._slean_spec_0.h");
        let declared = |f: &Name| *f == own;
        let mut names = CopyNames::new(&declared);
        let mut take = |g: &str, i, h: &str| names.take(&n(g), i, &n(h)).is_some();
        assert!(!take("f", 0, "h"));
        assert!(take("f", 1, "h") && take("f", 1, "h"));
        assert!(take("f", 0, "h._boxed") && !take("f", 0, "h._boxed._copy"));
        assert!(take("f", 0, "a._slean_spec_1.b") && !take("f._slean_spec_0.a", 1, "b"));
    }

    fn fdecl(name: &str, params: Vec<Param>, ty: IrType, body: FnBody, max_var: u32) -> Decl {
        Decl::Fdecl {
            name: Name::from_dotted(name),
            params,
            ty,
            body,
            info: DeclInfo {
                max_var,
                ..Default::default()
            },
        }
    }

    fn param(x: VarId, ty: IrType) -> Param {
        Param {
            x,
            borrow: false,
            ty,
        }
    }

    /// spec 046 FR7: `g f x y := f x y` called as `g eq._boxed`: its copy applies `eq` through the
    /// inlined `_boxed` wrapper (`eq x y`, then `box`), and declares the inlined body's variables
    /// in its `max_var`, from which later passes (spec 015 FR23's inlining) name their own; a
    /// closure applied where it is made is a direct call the same way.
    #[test]
    fn a_copy_inlines_the_wrapper_and_counts_its_variables() {
        let eq = fdecl(
            "eq",
            vec![param(1, IrType::Object), param(2, IrType::Object)],
            IrType::UInt8,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    3,
                    IrType::UInt8,
                    Expr::Lit(LitVal::Num(Nat::Small(1)), LitObj(0)),
                )],
                term: Terminal::Ret(Arg::Var(3)),
            },
            3,
        );
        let wrapper = fdecl(
            "eq._boxed",
            vec![param(1, IrType::Object), param(2, IrType::Object)],
            IrType::Tagged,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::UInt8,
                        Expr::Fap(Name::from_dotted("eq"), vec![Arg::Var(1), Arg::Var(2)]),
                    ),
                    Instr::Vdecl(4, IrType::Tagged, Expr::Box(IrType::UInt8, 3)),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
            4,
        );
        let g = fdecl(
            "g",
            vec![
                param(1, IrType::Object),
                param(2, IrType::Object),
                param(3, IrType::Object),
            ],
            IrType::Tagged,
            FnBody {
                instrs: vec![Instr::Vdecl(
                    4,
                    IrType::Tagged,
                    Expr::Ap(1, vec![Arg::Var(2), Arg::Var(3)]),
                )],
                term: Terminal::Ret(Arg::Var(4)),
            },
            4,
        );
        let caller = fdecl(
            "caller",
            vec![param(1, IrType::Object), param(2, IrType::Object)],
            IrType::Tagged,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Pap(Name::from_dotted("eq._boxed"), vec![]),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Tagged,
                        Expr::Fap(
                            Name::from_dotted("g"),
                            vec![Arg::Var(3), Arg::Var(1), Arg::Var(2)],
                        ),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
            4,
        );
        let all: Vec<Arc<Decl>> = [eq, wrapper, g, caller].into_iter().map(Arc::new).collect();
        let decl = |n: &Name| all.iter().find(|d| d.name() == n).cloned();
        let plan = plan(&all[3..], &decl, &mut CopyNames::new(&|_| false));
        let [copy] = plan.copies.as_slice() else {
            panic!("one copy: {:?}", plan.copies);
        };
        let Decl::Fdecl { body, info, .. } = copy else {
            panic!("a function");
        };
        assert!(
            body.instrs.iter().any(|i| matches!(
                i,
                Instr::Vdecl(_, _, Expr::Fap(f, _)) if f.to_string() == "eq"
            )),
            "the wrapper inlined: {body:?}"
        );
        assert!(
            max_var(body) <= info.max_var,
            "max_var {} below the body's {}",
            info.max_var,
            max_var(body)
        );
        // Applied where it is made (`g` inlined into the caller): a direct call of `eq`, the
        // closure released, `max_var` counting the inlined variables.
        let applies = fdecl(
            "applies",
            vec![param(1, IrType::Object), param(2, IrType::Object)],
            IrType::Tagged,
            FnBody {
                instrs: vec![
                    Instr::Vdecl(
                        3,
                        IrType::Object,
                        Expr::Pap(Name::from_dotted("eq._boxed"), vec![]),
                    ),
                    Instr::Vdecl(
                        4,
                        IrType::Tagged,
                        Expr::Ap(3, vec![Arg::Var(1), Arg::Var(2)]),
                    ),
                ],
                term: Terminal::Ret(Arg::Var(4)),
            },
            4,
        );
        let none = |_: &Name| false;
        let plan = super::plan(&[Arc::new(applies)], &decl, &mut CopyNames::new(&none));
        let Some(Decl::Fdecl { body, info, .. }) = plan.rewritten.values().next() else {
            panic!("the application rewritten");
        };
        assert!(
            !body
                .instrs
                .iter()
                .any(|i| matches!(i, Instr::Vdecl(_, _, Expr::Ap(..)))),
            "no application left: {body:?}"
        );
        assert!(body.instrs.iter().any(|i| matches!(
            i,
            Instr::Vdecl(_, _, Expr::Fap(f, _)) if f.to_string() == "eq"
        )));
        assert!(
            body.instrs
                .iter()
                .any(|i| matches!(i, Instr::Dec { x: 3, .. }))
        );
        assert!(max_var(body) <= info.max_var);
    }
}
