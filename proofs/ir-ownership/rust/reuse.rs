//! spec 048 FR5: a new object is written into a cell the function has just emptied, instead of
//! freeing the one and allocating the other. Lean's compiler does this ([`Expr::Reuse`], its
//! `ResetReuse.lean`), but where a join point's body can take the cell it does not look at the code
//! before the jump, and frees it there.
//!
//! [`reuse_cells`] proposes; two checks, each proved in Lean, decide. [`moved`]: the new code is the
//! old one with frees moved later, some to a constructor that writes the cell, so it returns what
//! the old code could return and ends when it does (`proofs/ir-ownership/Own/Same.lean`).
//! [`super::own::certify`]: a cell written is the function's alone, of that constructor's layout, and
//! nothing reads it after. A function either says no to is compiled as it was.

#![forbid(unsafe_code)]

use crate::code::FxMap;
use crate::name::Name;
use crate::types::{
    Alt, Arg, CtorInfo, Decl, Expr, FnBody, Instr, JoinPointId, Param, Terminal, VarId,
};

use super::own;

/// The longest function that is looked at, in instructions: the checks take a pass over the state
/// at each.
const MAX_INSTRS: usize = 20_000;

/// Whether `new` is `old` with frees moved later, some to a constructor of the cell's layout that
/// writes it (`Own.movedB`). `pend`: the variables whose cells the old code has freed and the new one
/// has not, yet.
pub fn moved(pend: &[VarId], old: &FnBody, new: &FnBody) -> bool {
    let mut pend = pend.to_vec();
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
                    || matches!((e, f), (Expr::Ctor(c, ys), Expr::Reuse(z, d, true, zs))
                        if c.is_ref() && c == d && ys == zs && take(&mut pend, *z));
                if !same || x != y || t != u || pend.contains(x) {
                    return false;
                }
                i += 1;
                k += 1;
            }
            (Some(Instr::Jdecl(j, ps, b)), Some(Instr::Jdecl(l, qs, c))) => {
                if j != l || ps != qs || !moved(&[], b, c) {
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
        (Terminal::Jmp(j, ys), Terminal::Jmp(l, zs)) => j == l && ys == zs && pend.is_empty(),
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
                    (Alt::Ctor(c, a), Alt::Ctor(d, b)) => c == d && moved(&pend, a, b),
                    (Alt::Default(a), Alt::Default(b)) => moved(&pend, a, b),
                    _ => false,
                })
        }
        _ => false,
    }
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

/// `b` with the cell of `x`, laid out as `c`'s, written by the first constructor of that layout on
/// each path, and freed at the start of an alternative without one; none if there is none at all.
fn fill(x: VarId, c: &CtorInfo, b: &FnBody) -> Option<FnBody> {
    for (k, i) in b.instrs.iter().enumerate() {
        if let Instr::Vdecl(y, ty, Expr::Ctor(d, ys)) = i
            && d.is_ref()
            && same_layout(c, d)
        {
            let mut b = b.clone();
            let write = Expr::Reuse(x, d.clone(), true, ys.clone());
            b.instrs[k] = Instr::Vdecl(*y, ty.clone(), write);
            return Some(b);
        }
    }
    let Terminal::Case {
        tid,
        x: on,
        x_ty,
        alts,
    } = &b.term
    else {
        return None;
    };
    let filled: Vec<Option<FnBody>> = alts.iter().map(|a| fill(x, c, body_of(a))).collect();
    if filled.iter().all(Option::is_none) {
        return None;
    }
    let alts = alts.iter().zip(filled).map(|(a, f)| {
        let b = f.unwrap_or_else(|| {
            let mut b = body_of(a).clone();
            if b.term != Terminal::Unreachable || !b.instrs.is_empty() {
                b.instrs.insert(0, Instr::Del(x));
            }
            b
        });
        match a {
            Alt::Ctor(c, _) => Alt::Ctor(c.clone(), b),
            Alt::Default(_) => Alt::Default(b),
        }
    });
    Some(FnBody {
        instrs: b.instrs.clone(),
        term: Terminal::Case {
            tid: tid.clone(),
            x: *on,
            x_ty: x_ty.clone(),
            alts: alts.collect(),
        },
    })
}

fn body_of(a: &Alt) -> &FnBody {
    match a {
        Alt::Ctor(_, b) | Alt::Default(b) => b,
    }
}

/// `b` with each cell freed in it written instead where [`fill`] finds a constructor for it.
fn rewrite(b: &FnBody, given: &Made, made: &mut Made, count: &mut usize) -> FnBody {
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
                    if let Some(filled) = fill(*x, c, &after) {
                        *count += 1;
                        rest = std::borrow::Cow::Owned(filled);
                        k = 0;
                        continue;
                    }
                }
                out.push(i.clone());
            }
            Instr::Jdecl(j, ps, jb) => {
                let mut inner = made.clone();
                let jb = rewrite(jb, given, &mut inner, count);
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
                    let b = rewrite(arm(*x, a, &mut inner), given, &mut inner, count);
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

/// What came of a function's proposal.
pub enum Outcome {
    /// No cell it frees is one it could write.
    Nothing,
    /// The function with that many cells written instead of freed, both checks saying yes.
    Written(Decl, usize),
    /// A check said no, and why.
    Refused(String),
}

/// `d` with new objects written into the cells it frees, where both checks say yes to that.
pub fn reuse_cells(d: &Decl, sigs: &dyn Fn(&Name) -> Option<own::Sig>) -> Outcome {
    let Decl::Fdecl {
        name,
        params,
        ty,
        body,
        info,
    } = d
    else {
        return Outcome::Nothing;
    };
    if !frees(body) || size(body) > MAX_INSTRS {
        return Outcome::Nothing;
    }
    let mut given = Given {
        params: FxMap::default(),
        made: Made::default(),
        changed: true,
    };
    while std::mem::take(&mut given.changed) {
        given.body(body, &mut Made::default());
    }
    let mut count = 0;
    let new = rewrite(body, &given.made, &mut Made::default(), &mut count);
    if count == 0 {
        return Outcome::Nothing;
    }
    if !moved(&[], body, &new) {
        return Outcome::Refused("the code is not the same".into());
    }
    let new = Decl::Fdecl {
        name: name.clone(),
        params: params.clone(),
        ty: ty.clone(),
        body: new,
        info: info.clone(),
    };
    match own::certify(&new, sigs) {
        Ok(_) => Outcome::Written(new, count),
        Err(e) => Outcome::Refused(e),
    }
}
