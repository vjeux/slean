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

use std::collections::HashMap;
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
    pub rewritten: HashMap<Name, Decl>,
    /// The copies, local to the unit.
    pub copies: Vec<Decl>,
}

/// The plan for the unit's functions `funcs`, reading callees with `decl` (the unit's and other
/// modules' declarations).
pub fn plan(funcs: &[Arc<Decl>], decl: &dyn Fn(&Name) -> Option<Arc<Decl>>) -> Plan {
    let local: std::collections::HashSet<Name> = funcs.iter().map(|d| d.name().clone()).collect();
    let mut plan = Plan::default();
    let mut made: HashMap<(Name, usize, Name), Option<(Name, bool)>> = HashMap::new();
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
        let new_body = rewrite_calls(
            body,
            &HashMap::new(),
            &constant,
            &mut |g: &Name, i: usize, h: &Name| -> Option<(Name, bool)> {
                let key = (g.clone(), i, h.clone());
                if let Some(n) = made.get(&key) {
                    return n.clone();
                }
                let copy = copy_for(g, i, h, decl, &local);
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
            plan.rewritten.insert(
                name.clone(),
                Decl::Fdecl {
                    name: name.clone(),
                    params: params.clone(),
                    ty: ty.clone(),
                    body: new_body,
                    info: info.clone(),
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
    known: &HashMap<VarId, Name>,
    constant: &dyn Fn(&Name) -> Option<Name>,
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
                    rewrite_calls(b, &known, constant, copy, changed),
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
                    Alt::Ctor(c, b) => {
                        Alt::Ctor(c.clone(), rewrite_calls(b, &known, constant, copy, changed))
                    }
                    Alt::Default(b) => {
                        Alt::Default(rewrite_calls(b, &known, constant, copy, changed))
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
/// `_slean_spec_<i>` component, then `h`'s components, distinct for every `(g, i, h)`.
fn copy_name(g: &Name, i: usize, h: &Name) -> Name {
    h.comps()
        .iter()
        .fold(g.str(&format!("_slean_spec_{i}")), |n, c| match c {
            Comp::Str(s) => n.str(s),
            Comp::Num(k) => n.num(*k),
        })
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
    local: &std::collections::HashSet<Name>,
) -> Option<(Vec<Decl>, bool)> {
    let arity = decl(h)?.params().len();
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
        let mut ps = params.clone();
        ps.remove(*k);
        copies.push(Decl::Fdecl {
            name: copy_name(name, *k, h),
            params: ps,
            ty: ty.clone(),
            body: specialize(body, p, h, &set)?,
            info: info.clone(),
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
fn specialize(b: &FnBody, p: VarId, h: &Name, set: &[(Name, usize)]) -> Option<FnBody> {
    let mut instrs = Vec::with_capacity(b.instrs.len());
    for ins in &b.instrs {
        match ins {
            Instr::Inc { x, .. } | Instr::Dec { x, .. } if *x == p => {}
            Instr::Vdecl(x, t, Expr::Ap(f, ys)) if *f == p => {
                instrs.push(Instr::Vdecl(
                    *x,
                    t.clone(),
                    Expr::Fap(h.clone(), ys.clone()),
                ));
            }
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
                instrs.push(Instr::Jdecl(*j, ps.clone(), specialize(jb, p, h, set)?));
            }
            other => instrs.push(other.clone()),
        }
    }
    let term = match &b.term {
        Terminal::Case { tid, x, x_ty, alts } => {
            let mut new_alts = Vec::with_capacity(alts.len());
            for a in alts {
                new_alts.push(match a {
                    Alt::Ctor(c, jb) => Alt::Ctor(c.clone(), specialize(jb, p, h, set)?),
                    Alt::Default(jb) => Alt::Default(specialize(jb, p, h, set)?),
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
